```python
from itertools import combinations, product
from functools import lru_cache
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

def indexed_counts(r, q, m):
    E = list(combinations(range(r+1), 2))
    t = r*q
    dp = np.zeros((t+1,) + (q,)*r, dtype=object)
    dp[(0,)*(r+1)] = 1
    for (i,j), copies in zip(E,m,strict=True):
        axes = tuple(v for v in (i,j) if v)
        for _ in range(copies):
            dp[1:] += np.roll(dp[:-1], (1,)*len(axes), axis=axes)
    print("indexed counts", (r,q), "lex m", m, "N_q, N_rq",
          dp[(q,)+(0,)*r], dp[(t,)+(0,)*r], flush=True)

indexed_counts(4,3,[2]*10)
indexed_counts(4,9,[8]*8+[4,0])
indexed_counts(5,3,[2]*11+[1,2,0,0])

@lru_cache(None)
def parts(C):
    if not C:
        return ((),)
    v = C[0]
    return tuple(Q for P in parts(C[1:])
                 for Q in [((v,),)+P] + [P[:j]+((v,)+P[j],)+P[j+1:]
                                         for j in range(len(P))])

def compact_proof(r, seconds):
    # Seek a small list of fixed targets that also works for 3 <= q < 9.
    end = monotonic()+seconds
    V = range(r+1)
    E = list(combinations(V,2))
    t = len(E)
    eye = np.eye(t,dtype=int)
    inc = np.array([[int(i in e) for e in E] for i in V])
    def row(d,w,b):
        return (d,*map(int,w),b)
    base = [row(-1,[0]*t,-3)]
    for e in eye:
        base.extend((row(0,-e,0),row(-1,e,-1)))
    base.extend((row(-2*r,[1]*t,-r),row(2*r,[-1]*t,r)))
    base.extend(row(0,inc[i]-inc[i+1],0) for i in range(r))

    templates = []
    for abc in product(range(3),repeat=r+1):
        A,B,C = (tuple(i for i in V if abc[i]==k) for k in (1,2,0))
        w = tuple(int(i in B and j not in A)+int(j in B and i not in A)
                  for i,j in E)
        for P in parts(C):
            part = {i:j for j,U in enumerate(P) for i in U}
            M = tuple(int(i in part and j in part and part[i]!=part[j])
                      for i,j in E)
            weights = sorted(a for a,miss in zip(w,M) if not miss)
            if len(weights)>2*r:
                templates.append((A,B,P,w,M,sum(weights[:2*r]),weights[2*r]))

    saved = {}
    ncert = 0
    @lru_cache(None)
    def possible(extra):
        nonlocal ncert
        if monotonic()>end:
            raise TimeoutError
        if any(core<=extra for a in extra for core in saved.get(a,())):
            return False
        add = sorted(extra)
        rows = np.array(base+add,dtype=int)
        A,b = rows[:,:-1],rows[:,-1]
        z = linprog([0]*(t+1)+[1],
                    A_ub=np.column_stack((A,-np.ones(len(A)))),b_ub=b,
                    bounds=(None,None),method="highs")
        assert z.success,z.message
        if z.fun<1e-8:
            return True
        y = [(j,Fraction(float(-v)).limit_denominator(10**7))
             for j,v in enumerate(z.ineqlin.marginals) if abs(v)>1e-12]
        L = lcm(*(x.denominator for _,x in y))
        y = [(j,int(x*L)) for j,x in y]
        assert all(x>0 for _,x in y)
        assert all(sum(x*int(col[j]) for j,x in y)==0 for col in A.T)
        assert sum(x*int(b[j]) for j,x in y)<0
        core = frozenset(add[j-len(base)] for j,_ in y if j>=len(base))
        assert core
        saved.setdefault(min(core),[]).append(core)
        ncert += 1
        return False

    def options(h):
        opts = set()
        for A,B,P,w,M,W,u in templates:
            d = sum(h[i] for i in A)-sum(h[i] for i in B)
            p = len(P) if B else sum(sum(h[i] for i in U)%2 for U in P)
            # Even when r > q-1, all mass after the cheapest 2r edges
            # costs at least u per unit, making this a valid lower bound.
            if d+W>=0 and 3*(d+W)-W+r*u>p-2:
                continue
            cut = row(d,w,p-2)
            opts.add(frozenset([cut,row(0,M,0)] if any(M) else [cut]))
        return [o for o in sorted(opts,key=lambda x:(len(x),sorted(x))) if possible(o)]

    H = [tuple(1 if i in pair else 2 for i in V) for pair in E]
    H += [tuple(0 if i==j else 2 for i in V) for j in V]
    root = options(H[0])
    print("r",r,"q>=3 root target",H[0],"surviving obstruction rows",
          [sorted(o) for o in root],flush=True)
    full = (1<<len(root))-1
    covers = []
    for h in H[1:]:
        opts = options(h)
        mask = sum(1<<j for j,R in enumerate(root)
                   if not any(possible(R|o) for o in opts))
        covers.append((h,mask))
        if mask == full:
            break

    # Smallest subcover among the targets tested.
    best = {0:()}
    for h,mask in covers:
        for old,inds in list(best.items()):
            new = old|mask
            if new not in best or len(best[new])>len(inds)+1:
                best[new] = inds+((h,mask),)
    if full in best:
        print("ALL ODD q>=3: one target always works after sorting degrees;",
              "root",H[0],"alternatives (target, excluded root branches)",
              [(h,[j for j in range(len(root)) if mask>>j&1])
               for h,mask in best[full]],"verified Farkas certificates",ncert,
              flush=True)
    else:
        print("no depth-one cover for q>=3; covered branch masks",covers,
              "verified Farkas certificates",ncert,flush=True)

for r,limit in [(4,50),(5,220)]:
    try:
        compact_proof(r,limit)
    except TimeoutError:
        print("q>=3 strengthening timed out for r",r,flush=True)
```
