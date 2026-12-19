```python
from itertools import product, combinations
from functools import lru_cache
from collections import defaultdict, Counter
from math import comb
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

Y = (0,15,15,15,15,15,15,0)
Amax = (3,33,33,33,33,33,33,3)
cases = ("00000000","00000001","00000010","00011000","10000001")
free = (3,5,6,7)

# Relative to the local bulk tag, store the attainable XORs at EVERY
# length j, not only at even j. Translation back adds bulk iff j is odd.
local = {}
for b in range(34):
    for m in range(8):
        if not b and m: continue
        a = b + m.bit_count()
        if a > 33: continue
        L = [0]*34
        for sub in range(8):
            if sub & ~m: continue
            h = sub.bit_count()
            t = (sub&1) ^ (sub&2) ^ (3 if sub&4 else 0)
            for j in range(h,h+b+1):
                L[j] |= 1<<t
        if L[32]&1: continue
        y = next(k-1 for k in range(1,17) if not L[2*k]&1)
        local[a,m] = y,tuple(L)

def face(bounds):
    out = defaultdict(list)
    for u in product(*(range(a+1) for a in bounds)):
        h = sum(u)
        if h<=96 and h%32==0:
            out[h,(u[1]+u[3])%32,(u[2]+u[3])%32].append(u)
    return out

# Independent indexed coefficient: evaluate at each tag character,
# aggregate the two faces by their three ordinary integer statistics,
# then invert the four-character transform at zero.
def coefficient(mult):
    signed = []
    for chi in range(4):
        polys = []
        for row in mult:
            plus = sum(a for t,a in enumerate(row) if (t&chi).bit_count()%2==0)
            minus = sum(row)-plus
            polys.append([sum((-1)**k*comb(minus,k)*comb(plus,j-k)
                              for k in range(max(0,j-plus),min(j,minus)+1))
                          for j in range(plus+minus+1)])
        halves = []
        for p in (polys[:4],polys[4:]):
            H = Counter()
            for a,b,c in product(*(range(len(x)) for x in p[:3])):
                base = p[0][a]*p[1][b]*p[2][c]
                for d in range((-a-b-c)%32,len(p[3]),32):
                    h = a+b+c+d
                    if h<=96:
                        H[h,(b+d)%32,(c+d)%32] += base*p[3][d]
            halves.append(H)
        F,H = halves
        signed.append(sum(n*H[96-h,-x%32,-y%32] for (h,x,y),n in F.items()))
    assert sum(signed)%4==0
    return sum(signed)//4,signed

def run(T):
    start = monotonic()
    dom = [[s for s,(y,L) in local.items()
            if s[0]<=a and y<=b and int(s[1].bit_count()>=2)==int(t)]
           for a,b,t in zip(Amax,Y,T)]
    top = tuple(max(s[0] for s in d) for d in dom)
    slack = sum(top)-191
    dom = [[s for s in d if s[0]>=a-slack] for a,d in zip(top,dom)]
    pool = IDPool()
    fresh = pool.id
    clauses = []
    def onehot(n):
        xs = [fresh() for _ in range(n)]
        clauses.append(xs)
        clauses.extend([-a,-b] for a,b in combinations(xs,2))
        return xs
    X = [onehot(len(d)) for d in dom]
    deficit = []
    for a,d,row in zip(top,dom,X):
        for k in range(1,1+a-min(s[0] for s in d)):
            q = fresh()
            deficit.append(q)
            clauses.extend([-x,q] for x,s in zip(row,d) if a-s[0]>=k)
    if len(deficit)>slack:
        clauses.extend(CardEnc.atmost(deficit,bound=slack,vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
    earlier = [[],[],[]]
    for d,row in zip(dom,X):
        now = [[],[],[]]
        for x,(_,m) in zip(row,d):
            k = m if m.bit_count()==1 else (7^m if m.bit_count()==2 else 0)
            if k:
                i = k.bit_length()-1
                if i: clauses.append([-x]+earlier[i-1])
                now[i].append(x)
        for i in range(3): earlier[i].extend(now[i])

    # Subtract an affine F_2^2-valued function on the cube to set the
    # bulk tags at 0,1,2,4 to zero. This preserves all 96-term projected
    # zero sums: both their lengths and their coordinate sums are even.
    bitrows = [onehot(16),onehot(16)]
    @lru_cache(None)
    def paritybit(mask,bit):
        q = fresh()
        for k,x in enumerate(bitrows[bit]):
            clauses.append([-x,q if (mask&k).bit_count()%2 else -q])
        return q

    @lru_cache(None)
    def disj(xs):
        if not xs: return None
        if len(xs)==1: return xs[0]
        q = fresh()
        clauses.extend([-x,q] for x in xs)
        return q
    @lru_cache(None)
    def layer(i,j):
        out = []
        for t in range(4):
            xs = tuple(x for x,s in zip(X[i],dom[i]) if local[s][1][j]>>t&1)
            out.append(0 if len(xs)==len(dom[i]) else disj(xs))
        return tuple(out)
    @lru_cache(None)
    def join(u,v):
        out = []
        for t in range(4):
            ways = set()
            for a,x in enumerate(u):
                y = v[t^a]
                if x is None or y is None: continue
                ways.add(tuple(sorted({z for z in (x,y) if z})))
            if () in ways: q = 0
            elif not ways: q = None
            elif all(len(w)==1 for w in ways):
                q = disj(tuple(sorted(w[0] for w in ways)))
            else:
                q = fresh()
                clauses.extend([-x for x in w]+[q] for w in ways)
            out.append(q)
        return tuple(out)
    @lru_cache(None)
    def half(i,u):
        return join(join(layer(i,u[0]),layer(i+1,u[1])),
                    join(layer(i+2,u[2]),layer(i+3,u[3])))

    F,H = face(top[:4]),face(top[4:])
    patterns = set()
    nw = 0
    for (h,x,y),us in F.items():
        for u in us:
            for v in H.get((96-h,-x%32,-y%32),()):
                nw += 1
                w = u+v
                mask = sum((w[i]&1)<<b for b,i in enumerate(free))
                patterns.add((mask,half(0,u),half(4,v)))
    forbids = set()
    for mask,u,v in patterns:
        for t,q in enumerate(join(u,v)):
            if q is None or (not mask and t): continue
            c = [-q] if q else []
            if mask:
                for bit in range(2):
                    p = paritybit(mask,bit)
                    c.append(-p if t>>bit&1 else p)
            forbids.add(tuple(c))
    clauses.extend(forbids)
    print("T",T,"slack",slack,"all projected vectors",nw,
          "distinct (bulk parity,face signatures)",len(patterns),
          "vars",pool.top,"clauses",len(clauses),flush=True)
    with Solver(name="g4",bootstrap_with=clauses) as solver:
        solver.conf_budget(180000)
        sat = solver.solve_limited()
        model = set(solver.get_model()) if sat else set()
        print("  exact avoider:",sat,"conflicts",solver.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,2),flush=True)
    if sat:
        states = [next(s for s,x in zip(d,row) if x in model) for d,row in zip(dom,X)]
        bulks = [0]*8
        for bit,row in enumerate(bitrows):
            k = next(k for k,x in enumerate(row) if x in model)
            for j,i in enumerate(free):
                bulks[i] |= ((k>>j)&1)<<bit
        mult = [[0]*4 for _ in range(8)]
        for row,(a,m),g in zip(mult,states,bulks):
            row[g] = a-m.bit_count()
            for t in (1,2,3):
                if m>>(t-1)&1: row[g^t] += 1
        extra = sum(map(sum,mult))-191
        for row in mult:
            for t in range(4):
                k = min(extra,row[t])
                row[t] -= k
                extra -= k
        assert sum(map(sum,mult))==191
        N,chars = coefficient(mult)
        print("  length-191 multiplicities (binary vertex order, tags 0,1,2,3):",
              mult,"indexed N96",N,"four character totals",chars,flush=True)
        assert N==0
    return sat

for T in cases:
    if run(T) is True: break
```
