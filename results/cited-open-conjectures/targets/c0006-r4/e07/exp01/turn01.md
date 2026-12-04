```python
from itertools import combinations, permutations, batched
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
import math, pickle, random, time
import numpy as np
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

work = Path(mkdtemp(prefix="mc3-ap12-27-"))
print("artifact directory:", work, flush=True)
N, Q, U = 27, range(11), range(11, 27)
pairs = list(combinations(range(N), 2))
walk = (0, 11, 1, 10, 2, 9, 3, 8, 4, 7, 5, 6)
steps = list(zip(walk, walk[1:]))
pool, F = IDPool(), []

def neg(x):
    return not x if type(x) is bool else -x

def clause(*xs):
    if not any(x is True for x in xs):
        F.append([x for x in xs if x is not False])

def key(a, b):
    return (a, b) if a < b else (b, a)

R = {(a,b): (False if b < 11 else pool.id(("R",a,b))) for a,b in pairs}
def red(a,b):
    return R[key(a,b)]

# T[x,j]: at least j clique vertices precede outsider x.
T = {(x,j):pool.id(("T",x,j)) for x in U for j in range(1,12)}
G = {(x,g):pool.id(("G",x,g)) for x in U for g in range(12)}
Z = {x:pool.id(("Z",x)) for x in U}
def before(a,b):
    if (a < 11) == (b < 11):
        return a < b
    return T[b,a+1] if a < 11 else -T[a,b+1]

clause(*Z.values())
for x,y in combinations(U,2):
    clause(-Z[x],-Z[y])
for x in U:
    for j in range(1,12):
        if j > 1:
            clause(-T[x,j],T[x,j-1])
        if x < 26:
            clause(-T[x,j],T[x+1,j])
    for g in range(12):
        lo = T[x,g] if g else True
        hi = -T[x,g+1] if g < 11 else True
        clause(-G[x,g],lo)
        clause(-G[x,g],hi)
        clause(neg(lo),neg(hi),G[x,g])
    for q in Q:
        clause(-Z[x],red(x,q))
    for y in U:
        if y != x:
            clause(-Z[x],-red(x,y))

for a,b,c in combinations(range(N),3):
    clause(neg(red(a,b)),neg(red(a,c)),neg(red(b,c)))

def ap_template(gaps, omit=None):
    v = []
    for g in range(12):
        v.extend(11+i for i,h in enumerate(gaps) if h == g)
        if g < 11 and g != omit:
            v.append(g)
    assert len(v) == 12
    return frozenset(key(v[i],v[j]) for i,j in steps if max(v[i],v[j]) >= 11)

one = [ap_template([g]) for g in range(12)]
print("insertion alternatives (one-based clique ranks):",
      [sorted(a+1 for a,b in p) for p in one])
for x in U:
    for g,p in enumerate(one):
        clause(-G[x,g],*(red(a,x) for a,b in sorted(p)))

n2 = 0
for g in range(12):
    for h in range(g,12):
        pats = {ap_template([g,h],q) for q in Q}
        # Discard only clauses subsumed by another clause in the same gap case.
        pats = [p for p in pats if not any(s < p for s in pats)]
        for x,y in combinations(U,2):
            sub = list(Q)+[x,y]
            for p in pats:
                clause(-G[x,g],-G[y,h],*(red(sub[a],sub[b]) for a,b in sorted(p)))
                n2 += 1
print("two-outsider deletion cases:", 78*120*11, "clauses after local subsumption:", n2)

# A length-h flag uses both endpoints. Even h starts left, odd h starts
# right; removing the first vertex reverses the orientation. A 12-flag
# is identically false. Thus all full-colouring AP checks are retained.
flags = {2:{p:neg(r) for p,r in R.items()}}
for h in range(3,13):
    flags[h] = {p:(pool.id(("P",h,*p)) if h < 12 else False) for p in pairs}
n0 = len(F)
for tr in combinations(range(N),3):
    for a,i,b in permutations(tr):
        s,t = before(a,i),before(i,b)
        if s is False or t is False:
            continue
        p = key(a,b)
        for h in range(3,13):
            inner = key(i,b) if h%2 == 0 else key(a,i)
            clause(neg(s),neg(t),R[p],neg(flags[h-1][inner]),flags[h][p])
print("full AP propagation/forbidding clauses:",len(F)-n0)

def card(lits,bound,lower=False):
    f = CardEnc.atleast if lower else CardEnc.atmost
    F.extend(f(lits=lits,bound=bound,vpool=pool,encoding=EncType.cardnetwrk).clauses)

for i in range(N):
    card([red(i,j) for j in range(N) if i!=j and red(i,j) is not False],11)
card([v for v in R.values() if v is not False],136,True)
# If A=e(Q,U), B=e(U), then A+B>=136 and A+2B<=16*11.
card([red(q,x) for q in Q for x in U],96,True)
print("base CNF:",pool.top,len(F),flush=True)

def count_dp(r):
    b = np.triu(~r,1).astype(np.int64)
    f = b
    for h in range(3,13):
        if h%2:
            f = b*(f.cumsum(axis=1)-f)
        else:
            f = b*(f[::-1].cumsum(axis=0)[::-1]-f)
    return int(f.sum())

def certify(r):
    assert np.array_equal(r,r.T) and not r.diagonal().any()
    tri = sum(bool(r[a,b] and r[b,c] and r[a,c])
              for a,b,c in combinations(range(N),3))
    nt = blue = 0
    for bunch in batched(combinations(range(N),12),32768):
        v = np.asarray(bunch,np.int8)
        ok = np.ones(len(v),bool)
        for i,j in steps:
            ok &= ~r[v[:,i],v[:,j]]
        nt += len(v)
        blue += int(ok.sum())
    assert nt == math.comb(N,12) and blue == count_dp(r)
    mask = hex(sum(1<<i for i,p in enumerate(pairs) if r[p]))
    print("CERTIFICATE:",mask,"triangles",tri,"/",math.comb(N,3),
          "blue AP12",blue,"/",nt,"red edges",int(r.sum())//2,flush=True)
    assert tri == blue == 0
    (work/"witness.txt").write_text(mask+"\n")

# Use triangle-free examples only to choose initial literal polarities.
# No type, position, or interleaving from these examples is a SAT constraint.
rng = random.Random(31227)
seeds = []
for m,sizes in [(5,[5,5,6,6,5]),(8,[4,4,4,3,3,3,3,3])]:
    table = np.array([[(i-j)%m in ({1,m-1} if m==5 else {1,4,7})
                       for j in range(m)] for i in range(m)],bool)
    word = [i for i,s in enumerate(sizes) for _ in range(s)]
    def graph(w):
        return table[np.ix_(w,w)]
    bestw = word[:]
    best = count_dp(graph(word))
    for restart in range(14):
        w = bestw[:] if restart%3 else word[:]
        if restart%3 == 0:
            rng.shuffle(w)
        val = count_dp(graph(w))
        for it in range(2600):
            if best == 0:
                break
            v = w[:]
            a,b = sorted(rng.sample(range(N),2))
            move = rng.randrange(4)
            if move == 0:
                v[a:b+1] = reversed(v[a:b+1])
            elif move == 1:
                v.insert(a,v.pop(b))
            elif move == 2:
                v.insert(b,v.pop(a))
            else:
                v[a],v[b] = v[b],v[a]
            if v == w:
                continue
            nv = count_dp(graph(v))
            temp = .24*(.0008/.24)**(it/2600)
            if nv<=val or rng.random()<math.exp((math.log1p(val)-math.log1p(nv))/temp):
                val,w = nv,v
                if val<best:
                    best,bestw = val,w[:]
    seeds.append(graph(bestw))
    print("polarity seed",m,"AP12 count",best,"order","".join(map(str,bestw)),flush=True)

def run():
    hints = [None]*12
    for r in seeds:
        for c in np.flatnonzero(r.sum(axis=1)==11):
            others = [i for i in range(N) if i!=c]
            for pos in range(N):
                order = others[:pos]+[int(c)]+others[pos:]
                rr = r[np.ix_(order,order)]
                q = list(map(int,np.flatnonzero(rr[pos])))
                u = [i for i in range(N) if i not in q]
                g = sum(i<pos for i in q)
                score = count_dp(rr)
                if hints[g] is None or score<hints[g][0]:
                    hints[g] = (score,rr,q,u,pos)
    print("best initial AP counts by centre gap:",[h[0] for h in hints],flush=True)
    data = (F,R,T,G,Z,hints)
    with (work/"instance.pkl").open("wb") as f:
        pickle.dump(data,f)
    for h in hints:
        if h[0] == 0:
            certify(h[1])
            return
    results = {}
    for g in sorted(range(12),key=lambda j:hints[j][0]):
        branch = [[-Z[x],G[x,g]] for x in U]
        score,rr,q,u,pos = hints[g]
        phys = q+u
        phase = []
        for (a,b),v in R.items():
            if v is not False:
                phase.append(v if rr[phys[a],phys[b]] else -v)
        for (x,j),v in T.items():
            phase.append(v if q[j-1]<phys[x] else -v)
        for x,v in Z.items():
            phase.append(v if phys[x]==pos else -v)
        with Solver(name="g4",bootstrap_with=F+branch,with_proof=True) as s:
            s.set_phases(phase)
            timer = Timer(9.0,s.interrupt)
            timer.start()
            try:
                ans = s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
            results[g] = ans
            print("gap",g,"answer",ans,"conflicts",s.accum_stats()["conflicts"],flush=True)
            if ans is False:
                CNF(from_clauses=F+branch).to_file(str(work/f"gap{g}.cnf"))
                (work/f"gap{g}.drup").write_text("\n".join(s.get_proof())+"\n")
            if ans is True:
                model = set(s.get_model())
                actual = sorted(range(N),key=lambda a:2*a+1 if a<11 else
                                2*sum(T[a,j] in model for j in range(1,12)))
                r = np.zeros((N,N),bool)
                for i,j in pairs:
                    v = red(actual[i],actual[j])
                    r[i,j] = r[j,i] = v is not False and v in model
                certify(r)
                return
    print("branch results (None = unresolved):",sorted(results.items()),flush=True)
run()
```
