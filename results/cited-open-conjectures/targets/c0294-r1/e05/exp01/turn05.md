```python
from hashlib import sha256
from itertools import combinations
from math import comb
from fractions import Fraction
from pysat.solvers import Glucose4, Minisat22

# Verify every SAT-dependent case of the refined ten-vertex lemma.
# W' = 4*N0 + 2*N1 + N2 < 4 leaves, apart from minimum semidegree 3:
# (a) one root of semidegree 1, at most one other vertex of semidegree 2;
# (b) a root of semidegree 2, at most two other vertices of semidegree 2.
def prove(wins, allowance):
    pairs = [(u,v) for u,v in combinations(range(10),2) if u//2 != v//2]
    ids = {e:i+1 for i,e in enumerate(pairs)}
    def arc(u,v):
        return ids[u,v] if u<v else -ids[v,u]
    nv = len(ids)
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    clauses = []
    def add(*c):
        clauses.append(list(c))

    for v in range(2,10):
        add(arc(0,v) if v in wins else arc(v,0))
    flags = []
    for u in range(1,10):
        e = fresh()
        flags.append(e)
        outgoing = [arc(u,v) for v in range(10) if v//2 != u//2]
        for sign in (-1,1):
            lits = [sign*x for x in outgoing]
            for s in combinations(lits,7):
                add(*s)
            for s in combinations(lits,6):
                add(e,*s)
    for s in combinations(flags,allowance+1):
        add(*(-e for e in s))

    dp = {}
    for w in wins:
        dp[1<<w,w] = fresh()
        add(dp[1<<w,w])
    for mask in range(0,1024,2):
        for v in range(1,10):
            state = dp.get((mask,v))
            if state is None:
                continue
            if mask == 1022:
                if v//2 != 0:
                    add(-state,-arc(v,0))
                continue
            for w in range(1,10):
                if mask>>w&1 or w//2 == v//2:
                    continue
                key = mask|1<<w,w
                if key not in dp:
                    dp[key] = fresh()
                add(-state,-arc(v,w),dp[key])

    h = sha256(f"p cnf {nv} {len(clauses)}\n".encode())
    for c in clauses:
        h.update((" ".join(map(str,c))+" 0\n").encode())
    print("Root outneighbors",wins,"CNF",nv,len(clauses),h.hexdigest(),flush=True)
    with Glucose4(bootstrap_with=clauses,with_proof=True) as search:
        assert search.solve() is False, ("unexpected local model",wins)
        proof = search.get_proof()

    # Different solver implementation; only unit propagation, no solve().
    # Retaining deleted clauses is sound because each addition is entailed.
    hp = sha256()
    checked = 0
    empty = False
    with Minisat22(bootstrap_with=clauses) as replay:
        for line in proof:
            hp.update((line+"\n").encode())
            if line.startswith("d"):
                continue
            xs = list(map(int,line.split()))
            assert xs and xs[-1] == 0
            c = xs[:-1]
            consistent,_ = replay.propagate(assumptions=[-x for x in c])
            assert not consistent, ("failed RUP",wins,checked,c)
            replay.add_clause(c)
            checked += 1
            empty |= not c
    assert empty
    print("UNSAT; checked RUP additions",checked,"proof SHA256",hp.hexdigest(),flush=True)

for wins,allowance in [((2,3),2),((2,4),2),((2,),1)]:
    prove(wins,allowance)

# Exhaust all regular outdegree profiles throughout the finite range,
# now using only the independently checked refined lemma.
def maxQ(r):
    best = -1
    count = 0
    for a in range(r+1):
        for b in range(a,r+1):
            for c in range(b,r+1):
                d = 2*r-a-b-c
                if not c<=d<=r:
                    continue
                count += 1
                p = [1]
                for x in (a,b,c,d):
                    f = [comb(r-x,2),x*(r-x),comb(x,2)]
                    z = [0]*(len(p)+2)
                    for i,y in enumerate(p):
                        for j,t in enumerate(f):
                            z[i+j] += y*t
                    p = z
                assert sum(p) == comb(r,2)**4
                best = max(best,4*(p[0]+p[8])+2*(p[1]+p[7])+p[2]+p[6])
    return best,count

worst = (Fraction(0),0)
totalprofiles = 0
for r in range(2,38):
    q,n = maxQ(r)
    totalprofiles += n
    C = comb(r,2)
    mean = Fraction(10*q,C**4)
    guaranteed = C**5 - (5*r*(r-1)*q)//4
    assert mean < 4 and guaranteed > 0
    worst = max(worst,(mean,r))
    if r in (2,9,10,37):
        print("r",r,"max refined Q",q,"mean W' at most",mean,
              "Hamiltonian selections at least",guaranteed,"of",C**5)
print("Finite range 2..37: profiles checked",totalprofiles,
      "largest mean bound",worst[0],"at r",worst[1])

r = 38
H = 3*r**5//8
B = 4*r**4
t,s = divmod(H,B)
lower = B*comb(t,2)+s*t
upper = comb(r,2)*r**3
assert lower > upper
print("r=38: H >=",H,"bins",B,"collision lower",lower,
      "no-cycle upper",upper,"excess",lower-upper)
p = lambda r: 9*r*r-352*r+256
assert p(39)>0 and p(40)-p(39)>0
print("r>=39: quadratic at 39",p(39),"first forward difference",
      p(40)-p(39),"second difference",18)
```
