```python
from itertools import combinations
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

# Dimension-free test: independently for each input coordinate draw (X,Y,Z)
# from the SAME arbitrary law on {+1,-1}^3. Kernel coefficients depend on
# the law but not on n. Unknowns sum c_S c_T over each Fourier orbit, counting
# (1,3) only once and equal-size orbits as ordered pairs.
K=[(1,1,0),(1,1,1),(1,3,0),(1,3,1)]+[(3,3,k) for k in range(4)]
deg=np.array([a+b-2*k for a,b,k in K])
mult=np.array([1+(a!=b) for a,b,k in K])
D=np.array([mult*(deg==i) for i in [0,2,4,6]])
d=np.array([1,0,0,0])
q=np.array([1,1,0,0,0,0,0,0])
def kernel(x,y,r):
    return np.array([x**(a-k)*y**(b-k)*r**k+
                     (y**(a-k)*x**(b-k)*r**k if a!=b else 0)
                     for a,b,k in K]).T
atoms=np.array([[(-1)**((j>>i)&1) for i in range(3)] for j in range(8)])
T=np.column_stack([atoms,atoms[:,0]*atoms[:,1],atoms[:,1]*atoms[:,2],atoms[:,2]*atoms[:,0]])
rng=np.random.default_rng(108)
def rows(laws):
    x,y,z,r,s,t=(laws@T).T
    return kernel(x,y,r)+kernel(y,z,s)+kernel(z,x,t)
def run(laws):
    R=rows(laws)
    sol=linprog(-q,A_ub=-R,b_ub=np.ones(len(R)),A_eq=D,b_eq=d,
                bounds=(None,None),method="highs")
    print("laws:",len(laws),sol.message,flush=True)
    if sol.success:
        print("bound", -sol.fun,"moments",sol.x,flush=True)
        for i in np.flatnonzero(sol.ineqlin.marginals < -1e-7):
            print("  active",np.round(laws[i],5),-sol.ineqlin.marginals[i],flush=True)
    return sol
def grid(L):
    bars=np.array(list(combinations(range(L+7),7)),int)
    return np.diff(bars,axis=1,prepend=-np.ones((len(bars),1),dtype=int),
                   append=np.full((len(bars),1),L+7))-1
laws=grid(9)/9
sol=run(laws)

# Compare finite n with sampling without replacement. For +1/-1 coordinate
# factors the normalized injective-assignment sum depends only on the two
# masks' sizes/intersection. Memoized deletion recursion on 4 joint counts.
from functools import lru_cache
@lru_cache(None)
def without(counts,I,J,B):
    if I+J+B==0: return 1
    k=1 if I else 2 if J else 3
    return sum(h*(-1)**((z&k).bit_count())*
               without(tuple(v-(m==z) for m,v in enumerate(counts)),I-(k==1),J-(k==2),B-(k==3))
               for z,h in enumerate(counts) if h)
from math import perm
def finite(n):
    C=grid(n)
    # Store only distinct pair marginals before constructing triangle rows
    F=[]
    for i,j in [(0,1),(1,2),(2,0)]:
        m=((np.arange(8)>>i)&1)+2*((np.arange(8)>>j)&1)
        M=np.column_stack([C[:,m==k].sum(axis=1) for k in range(4)])
        U,idx=np.unique(M,axis=0,return_inverse=True)
        F.append(np.array([[(without(tuple(map(int,u)),a-k,b-k,k)+
                             (without(tuple(map(int,u)),b-k,a-k,k) if a!=b else 0))/
                            perm(n,a+b-k) for a,b,k in K] for u in U])[idx])
    R=sum(F)
    sol=linprog(-q,A_ub=-R,b_ub=np.ones(len(R)),A_eq=D,b_eq=d,
                bounds=(None,None),method="highs")
    print("finite",n,(str(Q(-sol.fun).limit_denominator(10**6)) if sol.success else sol.message),flush=True)
    if sol.success:
        for i in np.flatnonzero(sol.ineqlin.marginals < -1e-7):
            print("  counts",C[i].tolist(),"weight",Q(-sol.ineqlin.marginals[i]).limit_denominator(10**6),flush=True)
for n in [10,11,12,13,15]: finite(n)
```
