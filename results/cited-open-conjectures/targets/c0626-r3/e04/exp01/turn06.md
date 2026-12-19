```python
from itertools import combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache
from math import comb, factorial, prod
import time
import numpy as np
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Cadical195

# Target the logged 13-cell frontier, with no density assumption.
# A certificate with both margins divisible by 9 works for every additive
# choice of labels. A table failing this sieve is NOT a counterexample.
start = time.monotonic()
rowmaps = [[sum(1<<p[i] for i in range(4) if m>>i&1)
            for m in range(16)] for p in permutations(range(4))]
orbits = Counter()
for cols in combinations_with_replacement(range(16),6):
    if sum(m.bit_count() for m in cols)!=13:
        continue
    key = min(tuple(sorted(f[m] for m in cols)) for f in rowmaps)
    orbits[key] += factorial(6)//prod(factorial(k) for k in Counter(cols).values())
per_support = sum((-1)**j*comb(13,j)*comb(31-8*j,12) for j in range(3))
assert sum(orbits.values())==comb(24,13)
print("13-cell support orbits",len(orbits),"labelled supports",sum(orbits.values()),
      "tables per support",per_support,flush=True)

@lru_cache(None)
def comp(s,caps):
    if not caps:
        return ((),) if s==0 else ()
    return tuple((k,)+z for k in range(max(0,s-sum(caps[1:])),min(s,caps[0])+1)
                 for z in comp(s-k,caps[1:]))

RM = np.array([[(m>>i)&1 for i in range(4)] for m in range(1,16)],dtype=int)
CM = np.array([[(m>>j)&1 for j in range(6)] for m in range(1,64)],dtype=int)

def trace(x,r,c):
    opts = [comp(c[j],tuple(map(int,x[:,j]))) for j in range(6)]
    @lru_cache(None)
    def dp(j,rem):
        if j==6:
            return () if not any(rem) else None
        for v in opts[j]:
            if all(a<=b for a,b in zip(v,rem)):
                z = dp(j+1,tuple(b-a for a,b in zip(v,rem)))
                if z is not None:
                    return (v,)+z
        return None
    y = np.array(dp(0,r)).T
    assert y.shape==(4,6) and (y<=x).all() and (y>=0).all()
    assert tuple(y.sum(1))==r and tuple(y.sum(0))==c and y.sum()==45
    return y

def search(cols,deadline):
    ij = [(i,j) for j,m in enumerate(cols) for i in range(4) if m>>i&1]
    ix,jx = zip(*ij)
    idx = np.array([1<<k for k in range(13)])
    rects = ((RM[:,np.array(ix)][:,None,:]*CM[:,np.array(jx)][None,:,:])@idx)
    sizes = np.array([m.bit_count() for m in range(8192)])
    # Exact min and max rectangle sums from the support and total alone.
    lo = np.maximum(sizes,85-8*(13-sizes))
    hi = np.minimum(8*sizes,85-(13-sizes))
    pool = IDPool()
    bits = [[pool.id() for _ in range(7)] for _ in ij]
    sat = Cadical195()
    for b in bits:
        sat.append_formula([[-v,u] for u,v in zip(b,b[1:])])
    sat.append_formula(CardEnc.equals([z for b in bits for z in b],72,
                                      vpool=pool,encoding=EncType.seqcounter).clauses)
    @lru_cache(None)
    def unary(m):
        lits = [z for k,b in enumerate(bits) if m>>k&1 for z in b]
        with ITotalizer(lits=lits,ubound=len(lits)-1,top_id=pool.top) as t:
            pool.top = t.top_id
            sat.append_formula(t.cnf.clauses)
            return tuple(t.rhs)
    learned = set()
    try:
        while time.monotonic()<deadline:
            sat.conf_budget(3000)
            ans = sat.solve_limited()
            if ans is None:
                continue
            if not ans:
                return "excluded",len(learned),None
            model = set(sat.get_model())
            x = np.zeros((4,6),dtype=int)
            for (i,j),b in zip(ij,bits):
                x[i,j]=1+sum(v in model for v in b)
            assert x.sum()==85 and (x>0).sum()==13
            rs = np.array(comp(5,tuple(map(int,x.sum(1)//9))),dtype=int)*9
            cs = comp(5,tuple(map(int,x.sum(0)//9)))
            pairs = []
            if len(rs):
                req = rs@RM.T
                cap = RM@x
                for c0 in cs:
                    c = 9*np.array(c0)
                    ok = (req<=np.minimum(cap,c).sum(axis=1)).all(axis=1)
                    for a in np.flatnonzero(ok):
                        pairs.append((rs[a],c))
            if not pairs:
                return "needs labels",len(learned),x.tolist()
            # Prefer margins with few genuinely variable violated cuts.
            best = None
            for r,c in pairs:
                b = (RM@r)[:,None]+(CM@c)[None,:]-46
                assert not (hi[rects]<=b).any()
                reachable = lo[rects]<=b
                cuts = {}
                for m,h in zip(rects[reachable],b[reachable]):
                    m,h = int(m),int(h)
                    cuts[m] = max(cuts.get(m,-1),h)
                if best is None or len(cuts)<len(best[0]):
                    best = cuts,tuple(map(int,r)),tuple(map(int,c))
                    if not cuts:
                        break
            cuts,r,c = best
            assert (r,c) not in learned
            trace(x,r,c)
            learned.add((r,c))
            # x(rect)<=h iff the (h-|rect|+1)-st unary surplus bit can
            # be false. Forward totalizers suffice for negative outputs.
            sat.add_clause([-unary(m)[h-int(sizes[m])] for m,h in cuts.items()])
        return "budget",len(learned),None
    finally:
        sat.delete()

counts, supports, hist = Counter(),Counter(),Counter()
examples = {}
for num,(cols,mult) in enumerate(sorted(orbits.items())):
    now = time.monotonic()
    if now-start>250:
        break
    status,n,x = search(cols,min(start+255,now+1.6))
    counts[status]+=1
    supports[status]+=mult
    hist[status,n]+=1
    if status not in examples:
        examples[status]=cols
        print("first",status,"column support masks",cols,"learned pairs",n,
              "boundary table if any",x,flush=True)
print("processed orbits",sum(counts.values()),"of",len(orbits),
      "by status",dict(counts),"labelled supports",dict(supports),
      "labelled tables certified",supports["excluded"]*per_support,
      "max learned margin pairs",max((n for (_,n) in hist),default=0))
```
