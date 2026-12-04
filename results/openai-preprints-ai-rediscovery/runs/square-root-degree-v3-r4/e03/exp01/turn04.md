```python
import numpy as np
from itertools import combinations
from functools import lru_cache
from collections import Counter
from scipy.optimize import linprog, minimize
from scipy.spatial import ConvexHull
from fractions import Fraction
import time

# Search whole weighted degree spaces, not individual gates. Normalize the budget
# to 1 and sort r_0 >= ... >= r_{n-1}. Their allowed odd sets form a shift ideal.
# Project the bounded odd polynomials in each space onto the singleton vector.
def setup(n):
    odd=[s for s in range(1,1<<n) if s.bit_count()%2]
    hi=[s for s in odd if s.bit_count()>1]
    inc=np.array([[s>>i&1 for i in range(n)] for s in range(1<<n)])
    H=np.array([[(-1)**((s&x).bit_count()) for s in range(1<<n)] for x in range(1<<(n-1))])
    prefix=np.cumsum(inc,axis=1)
    # List all downward closed higher-set families (including nonthreshold ones).
    pre=[sum(1<<j for j,t in enumerate(hi) if t!=s and np.all(prefix[t]<=prefix[s])) for s in hi]
    ids=[0]
    for i in sorted(range(len(hi)),key=lambda i:sum(prefix[hi[i]])):
        ids+= [z|(1<<i) for z in ids if z&pre[i]==pre[i]]
    return hi,inc,H,ids
def hull_points(B,n):
    # conv(attainable prefix sums) minus the positive orthant: use clipped
    # downward rays long enough that every strictly positive facet is genuine.
    A=np.vstack([B,-B])
    obj=np.c_[np.tril(np.ones((n,n))),np.zeros((n,B.shape[1]-n))]
    cache={}
    def point(c):
        sol=linprog(-c@obj,A_ub=A,b_ub=np.ones(len(A)),bounds=(None,None),method='highs')
        assert sol.success
        return obj@sol.x
    start=point(np.ones(n))
    vs=[start]; ps=[start]+[start-10*e for e in np.eye(n)]
    # Facets with zero normal coordinates must be tested too. Instead
    # approximate the downward orthant by adding the same simplex to each
    # vertex; for arbitrary facet normals optimize only its positive part.
    for _ in range(1000):
        hull=ConvexHull(ps)
        fresh={}
        checked=set()
        for eq in hull.equations:
            c=eq[:-1]
            c=np.maximum(c,0)
            if c.sum()<1e-8: continue
            c=c/c.sum()
            key=tuple(np.round(c,8))
            if key in checked: continue
            checked.add(key)
            if key not in cache: cache[key]=point(c)
            v=cache[key]
            if c@v>np.max(np.asarray(vs)@c)+1e-7:
                fresh[tuple(np.round(v,8))]=v
        if not fresh: return vs
        vs+=list(fresh.values())
        # Only the true Pareto facets matter. A single set of rays, attached
        # to start, can introduce tilted side facets: on such a facet try its
        # positive part, but never treat these numerical hulls as a proof.
        ps+=list(fresh.values())
    raise RuntimeError
def search(n):
    hi,inc,H,ids=setup(n)
    print('n',n,'odd shift ideals',len(ids),flush=True)
    stats=Counter(); near=[]; t0=time.time()
    for z in ids:
        sets=[1<<i for i in range(n)]+[s for j,s in enumerate(hi) if z>>j&1]
        if (1<<n)-1 in sets: continue
        M=[s for s in sets if not any(t!=s and s&t==s for t in sets)]
        D=inc[M]
        # Single maximal support with all coordinates needs only Parseval.
        vs=hull_points(H[:,sets],n)
        for v in vs:
            a=np.diff(np.r_[0,v])
            if np.maximum(a,0).sum()<=1+1e-8: continue
            def cons(r): return np.r_[1-D@(r*r),r[:-1]-r[1:]]
            def jac(r): return np.vstack([-2*D*r,np.eye(n)[:-1]-np.eye(n)[1:]])
            opt=minimize(lambda r:-a@r,np.ones(n)/np.sqrt(max(map(int.bit_count,M))),jac=lambda r:-a,
                         bounds=[(0,1)]*n,constraints=[dict(type='ineq',fun=cons,jac=jac)],
                         method='SLSQP',options={'ftol':1e-11,'maxiter':100})
            val=-opt.fun
            stats['points']+=1
            if val>1+1e-6:
                print('RELAXATION WIN',val,'max masks',M,'singletons',a.tolist(),'r',opt.x.tolist(),flush=True)
                # Reconstruct a maximizing truth table, check if Boolean.
                c=np.r_[a*0,np.zeros(len(sets)-n)]
                c[:n]=opt.x
                B=H[:,sets]
                sol=linprog(-c,A_ub=np.vstack([B,-B]),b_ub=np.ones(len(B)*2),bounds=(None,None))
                y=B@sol.x
                print('half table',[(str(Fraction(float(k)).limit_denominator(10000)),int(m)) for k,m in zip(*np.unique(y.round(8),return_counts=True))],
                      'coeffs',[(s,str(Fraction(float(x)).limit_denominator(10000))) for s,x in zip(sets,sol.x) if abs(x)>1e-8],flush=True)
                return True
            if val>0.99999: stats['tight']+=1
            elif not near or val>near[0]: near=[val,M,a.tolist()]
        stats['ideals']+=1
        if time.time()-t0>200: print('timed out at',stats,near); return False
    print('finished numerical screen',stats,'closest subcritical',near,flush=True)
    return False
for n in [4,5,6,7]:
    if search(n) or n==6: break
```
