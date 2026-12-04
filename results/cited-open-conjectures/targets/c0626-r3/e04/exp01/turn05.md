```python
from functools import lru_cache
from itertools import permutations
from collections import Counter
import math, time
import numpy as np
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Cadical195

# Search the remaining min-cell-2 strata with an exact integer master.
# Learn violated-cut disjunctions for every symmetry image of each witness.
# Use only multiples-of-9 margins: every hit works without knowing the labels.
@lru_cache(None)
def comp(s,caps):
    if not caps:
        return ((),) if s == 0 else ()
    return tuple((a,)+b for a in range(max(0,s-sum(caps[1:])),min(s,caps[0])+1)
                 for b in comp(s-a,caps[1:]))

masks = np.array([[(m>>i)&1 for i in range(4)] for m in range(1,16)],dtype=int)
@lru_cache(None)
def perms(v):
    return tuple(sorted(set(permutations(v))))

def hit(x):
    rs = np.array(comp(5,tuple(map(int,x.sum(1)//9))),dtype=int)
    cs = comp(5,tuple(map(int,x.sum(0)//9)))
    req = 9*rs@masks.T
    caps = masks@x
    # Prefer broad, balanced certificates.
    for c in sorted(cs,key=lambda v:(sum(k*k for k in v),v)):
        ids = np.flatnonzero((req<=np.minimum(caps,9*np.array(c)).sum(1)).all(1))
        if len(ids):
            r = min((tuple(map(int,rs[i])) for i in ids),key=lambda v:(sum(k*k for k in v),v))
            return r,c
    return None

def labelled_total(a):
    # A thin column is all 2. Each active column receives positive surplus.
    poly = [len(comp(s,(6,6,6,6))) if s else 0 for s in range(25)]
    p = [1]
    for _ in range(a):
        u = [0]*min(38,len(p)+24)
        for i,v in enumerate(p):
            for j in range(min(25,len(u)-i)):
                u[i+j] += v*poly[j]
        p = u
    return math.comb(6,a)*p[37]

def run(a):
    start = time.monotonic()
    pool = IDPool()
    sat = Cadical195()
    xbits = [[tuple(pool.id() for _ in range(6)) if j<a else ()
              for j in range(6)] for i in range(4)]
    for row in xbits:
        for b in row:
            sat.append_formula([[-v,u] for u,v in zip(b,b[1:])])
    allbits = [z for row in xbits for b in row for z in b]
    sat.append_formula(CardEnc.equals(allbits,37,vpool=pool,encoding=EncType.seqcounter).clauses)
    for j in range(a):
        sat.add_clause([xbits[i][j][0] for i in range(4)])

    # A totalizer output is forced true when its threshold is met.
    # Outputs are used only positively as inputs or negatively as violations.
    @lru_cache(None)
    def unary(lits,lim):
        if not lits or lim<=0:
            return ()
        if len(lits)==1:
            return lits
        with ITotalizer(lits=lits,ubound=min(lim,len(lits))-1,top_id=pool.top) as t:
            pool.top = t.top_id
            sat.append_formula(t.cnf.clauses)
            return tuple(t.rhs[:lim])

    @lru_cache(None)
    def column(m,j,d):
        I = [i for i in range(4) if (m>>i)&1]
        base = 2*len(I)
        cap = 9*d
        ls = tuple(z for i in I for z in xbits[i][j])
        return min(base,cap), unary(ls,min(len(ls),cap-base))

    @lru_cache(None)
    def cut(m,c):
        parts = [column(m,j,d) for j,d in enumerate(c)]
        lits = tuple(z for _,vs in parts for z in vs)
        return sum(b for b,_ in parts),unary(lits,min(45,len(lits)))

    learned = set()
    def forbid(r,c):
        if (r,c) in learned:
            return
        learned.add((r,c))
        disj = []
        for m in range(1,16):
            n = 9*sum(r[i] for i in range(4) if (m>>i)&1)
            if n==0:
                continue
            base,ls = cut(m,c)
            n -= base
            if n>len(ls):
                return  # this pair is already impossible throughout the stratum
            if n>0:
                disj.append(-ls[n-1])
        sat.add_clause(disj)

    def orbit(r,c):
        for v in perms(c[:a]):
            for w in perms(c[a:]):
                for u in perms(r):
                    forbid(u,v+w)

    if a>=5:
        orbit((2,1,1,1),(1,1,1,1,1,0))
    iterations = 0
    while time.monotonic()-start < 53:
        sat.conf_budget(30000)
        ans = sat.solve_limited()
        if ans is None:
            continue
        if not ans:
            print("active",a,"UNSAT: all",labelled_total(a),"labelled tables excluded;",
                  "orbits learned online",iterations,"margin constraints",len(learned),flush=True)
            sat.delete()
            return
        model = set(sat.get_model())
        x = np.array([[2+sum(z in model for z in bs) for bs in row] for row in xbits])
        assert x.sum()==85 and (x.sum(0)>=9).sum()==a
        w = hit(x)
        if w is None:
            print("active",a,"explicit boundary for multiples-of-9 sieve:",x.tolist(),
                  "row/col packet capacities",(x.sum(1)//9).tolist(),(x.sum(0)//9).tolist(),
                  "orbits learned online",iterations,"not a counterexample",flush=True)
            sat.delete()
            return
        assert w not in learned
        orbit(*w)
        iterations += 1
    print("active",a,"budget stopped; online orbits",iterations,"constraints",len(learned),
          "stratum size",labelled_total(a),flush=True)
    sat.delete()

for a in (5,6,3,4):
    run(a)
```
