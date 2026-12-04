```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

@lru_cache(None)
def parts(C):
    if not C:
        return ((),)
    v = C[0]
    return tuple(Q for P in parts(C[1:])
                 for Q in [((v,),)+P]+[P[:i]+((v,)+P[i],)+P[i+1:]
                                       for i in range(len(P))])

def search(r, seconds):
    end = monotonic()+seconds
    n = r+1
    V = range(n)
    E = list(combinations(V,2))
    t = len(E)
    eye = np.eye(t,dtype=int)
    inc = np.array([[int(i in e) for e in E] for i in V])
    def row(d,w,b):
        return (int(d),*map(int,w),int(b))
    base = [row(-1,[0]*t,-9)]
    for e in eye:
        base += [row(0,-e,0),row(-1,e,-1)]
    base += [row(-2*r,[1]*t,-r),row(2*r,[-1]*t,r)]
    base += [row(0,inc[i]-inc[i+1],0) for i in range(n-1)]

    templates = []
    for abc in product(range(3),repeat=n):
        A,B,C = (tuple(i for i in V if abc[i]==k) for k in (1,2,0))
        w = tuple(int(i in B and j not in A)+int(j in B and i not in A)
                  for i,j in E)
        for P in parts(C):
            blocks = {i:k for k,U in enumerate(P) for i in U}
            M = tuple(int(i in blocks and j in blocks and blocks[i]!=blocks[j])
                      for i,j in E)
            weights = sorted(a for a,miss in zip(w,M) if not miss)
            if len(weights)>2*r:
                templates.append((A,B,P,w,M,sum(weights[:2*r]),weights[2*r]))

    def options(h):
        opts = set()
        for A,B,P,w,M,W,u in templates:
            d = sum(h[i] for i in A)-sum(h[i] for i in B)
            p = len(P) if B else sum(sum(h[i] for i in U)%2 for U in P)
            if d+W>=0 and 9*(d+W)-W+r*u>p-2:
                continue
            cut = row(d,w,p-2)
            opts.add(frozenset([cut,row(0,M,0)] if any(M) else [cut]))
        return sorted(opts,key=lambda s:(len(s),sorted(s)))

    # Learn infeasible subsets only from exact nonnegative integer
    # combinations of the input inequalities, never from primal tolerances.
    cores = {}
    counts = Counter()
    @lru_cache(None)
    def solve(extra):
        if monotonic()>end:
            raise TimeoutError
        for a in extra:
            if any(core<=extra for core in cores.get(a,())):
                counts["core hits"] += 1
                return None
        add = sorted(extra)
        rows = np.array(base+add,dtype=np.int64)
        A,b = rows[:,:-1],rows[:,-1]
        z = linprog([0]*(t+1)+[1],
                    A_ub=np.column_stack((A,-np.ones(len(A)))),b_ub=b,
                    bounds=(None,None),method="highs")
        assert z.success,z.message
        if z.fun<1e-8:
            return z.x[:-1]
        nonzero = [(j,Fraction(float(-v)).limit_denominator(10**7))
                   for j,v in enumerate(z.ineqlin.marginals) if abs(v)>1e-12]
        den = lcm(*(v.denominator for _,v in nonzero))
        y = [(j,int(v*den)) for j,v in nonzero]
        assert all(v>=0 for j,v in y)
        assert all(sum(v*int(a[j]) for j,v in y)==0 for a in A.T)
        assert sum(v*int(b[j]) for j,v in y)<0
        core = frozenset(add[j-len(base)] for j,v in y if j>=len(base) and v)
        assert core
        cores.setdefault(min(core),[]).append(core)
        counts["exact Farkas certificates"] += 1
        return None

    H = []
    for i,j in E:
        H.append(tuple(1 if k in (i,j) else 2 for k in V))
    for i in V:
        H.append(tuple(0 if k==i else 2 for k in V))

    opts = {}
    for h in H:
        opts[h] = [o for o in options(h) if solve(o) is not None]
    print("r",r,"root-feasible alternative counts by target",
          [(h,len(opts[h])) for h in H],flush=True)

    @lru_cache(None)
    def arr(a):
        return np.array(a[:-1])
    def holds(o,x):
        return all(arr(a)@x<=a[-1]+1e-7 for a in o)

    def visit(extra,x,remaining,depth):
        counts["nodes"] += 1
        counts["max depth"] = max(counts["max depth"],depth)
        # At a feasible sample, prefer branching on a target not obstructed
        # there. Every alternative of the chosen target is still explored.
        avail = [h for h in remaining if not any(o<=extra for o in opts[h])]
        unblocked = [h for h in avail if not any(holds(o,x) for o in opts[h])]
        if not unblocked:
            xx = tuple(Fraction(float(v)).limit_denominator(10**7) for v in x)
            def exact(a):
                return sum(c*v for c,v in zip(a[:-1],xx))<=a[-1]
            assert all(map(exact,base)) and all(map(exact,extra))
            if all(any(all(map(exact,o)) for o in opts[h]) for h in H):
                print("simultaneously obstructed RELAXATION, r",r,
                      "(q,m)",tuple(map(str,xx)),flush=True)
                return True
            unblocked = avail
        h = min(unblocked,key=lambda h:len(opts[h]))
        remaining = tuple(k for k in avail if k!=h)
        for o in opts[h]:
            more = extra|o
            point = solve(more)
            if point is not None and visit(more,point,remaining,depth+1):
                return True
        return False

    x = solve(frozenset())
    assert x is not None
    witness = visit(frozenset(),x,H,0)
    print("r",r,"RELAXED WITNESS" if witness else
          "PROVED EVERY ODD q >= 9 HAS AN rq-FACTOR FOR EVERY PROFILE",
          dict(counts),flush=True)

for r,limit in [(4,50),(5,225)]:
    try:
        search(r,limit)
    except TimeoutError:
        print("r",r,"timeout; no all-exponent conclusion",flush=True)
```
