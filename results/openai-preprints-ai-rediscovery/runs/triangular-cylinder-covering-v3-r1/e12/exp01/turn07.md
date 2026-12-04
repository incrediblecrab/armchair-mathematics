```python
import numpy as np
from itertools import combinations, product
from functools import lru_cache
from math import hypot, sqrt
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Eliminate the t-grid. A window is a rectangle of consecutive fraction bins
# at EVERY t. Its four walls are planar, so it is convex. In either viewing
# direction its visible wall patches project with disjoint interiors, even
# for a selection of bins that changes arbitrarily with t.
@lru_cache(None)
def walls(n):
    ends=list(combinations(range(n+1),2))
    windows=list(product(ends,ends,(1,-1)))
    # Oriented flux forms in (t',x',y'). At left/right walls include t/n;
    # at bottom/top walls include (1-t)/n. Replace both by min(t,1-t)/n.
    forms=np.zeros((len(windows),n*n,4,3))
    for k,((l,r),(d,u),f) in enumerate(windows):
        for i,j in product(range(l,r),range(d,u)):
            idx=i*n+j
            if i==l: forms[k,idx,0]=f*np.array([.5-l/n,-1,0])
            if i==r-1: forms[k,idx,1]=f*np.array([r/n-.5,1,0])
            if j==d: forms[k,idx,2]=f*np.array([d/n-.5,0,-1])
            if j==u-1: forms[k,idx,3]=f*np.array([.5-u/n,0,1])
    return forms,windows

def price(n,p,q,detail=False):
    forms,ws=walls(n)
    v=np.array([1.,p,q])
    G=np.maximum(0,forms@v).sum(axis=2)
    # For every distribution d of demand among transverse bins, some window
    # prices at least z. Equivalently a mixture of windows pays z in EVERY bin.
    mat=csr_matrix(np.column_stack((G,-np.ones(len(ws)))))
    eq=np.r_[np.ones(n*n),0.].reshape(1,-1)
    res=linprog(np.r_[np.zeros(n*n),1.],A_ub=mat,b_ub=np.zeros(len(ws)),
                A_eq=eq,b_eq=[1.],method='highs')
    assert res.success,res.message
    val=n*res.fun/sqrt(.5+p*p+q*q)
    if detail:
        ix=np.flatnonzero(res.ineqlin.marginals < -1e-8)
        mix=-res.ineqlin.marginals[ix]
        assert np.min(mix@G[ix])>=res.fun-1e-8 and abs(sum(mix)-1)<1e-8
        print(" certificate",[(ws[i],round(float(w),7)) for i,w in zip(ix,mix)],
              "least-paid bin flux",res.fun)
    return val

# Ratios >=1 price an arbitrarily fine t-mesh with the same transverse bins.
pq=[(.5,.5),(.53125,.46875),(.625,.375),(.875,.125),
    (.375,.375),(.625,.625),(.75,.5),(.5,.25),(.5,0.),(.25,.25),
    (0.,0.),(1.,.25),(1.5,.75),(2.,1.),(4.,4.)]
for n in (2,3,4,5,6,8):
    print("transverse",n,"wall lower bounds",[(pq[i],round(price(n,*pq[i]),7))
                                               for i in range(len(pq))],flush=True)

# Sample all slope chambers for the coarsest nontrivial transverse grid.
# Add the lines where a wall flux changes sign.
grid=np.unique(np.r_[np.linspace(0,1,33),1.25,1.5,2.,3.,5.,10.,50.])
vals=sorted((price(2,p,q),float(p),float(q)) for p in grid for q in grid if q<=p)
print("lowest 2x2",vals[:12])
for p,q in [(.5,.5),(.625,.375),(vals[0][1],vals[0][2])]:
    print("direction",p,q)
    price(2,p,q,True)
```
