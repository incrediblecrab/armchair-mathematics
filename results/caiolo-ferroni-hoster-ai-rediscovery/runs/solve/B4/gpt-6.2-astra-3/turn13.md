```python
from math import comb
from fractions import Fraction as F
from functools import cache
import numpy as np, sympy as sp
@cache
def path(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
def contribution(d,e,g):
    v=[0]*(len(g)+len(path(d-e))-1)
    for i,b in enumerate(path(d-e)):
        for j,t in enumerate(g):v[i+j]+=(-1)**(d-1)*b*t
    return v
@cache
def unif(r,n,e):
    if not r:return (1,)
    p=[0]*((r-e)//2+1)
    for j in range(r):
        for i,v in enumerate(contribution(r-j,e,unif(j,j,0))):p[i]+=comb(n,j)*v
    return tuple(p)
def pure(r,n,h):
    b=F(comb(n,r-1),comb(h,r-1))
    return [x-comb(n,r-1)*u+b*t for x,u,t in zip(unif(r,n,1),unif(r-1,r-1,0),unif(r-1,h,0))]
for r in [5,6,9,10,15]:
    for n in [2*r,1000,10**6]:
        hs=sorted(set([r-1,r,int(n**0.66),n//2,n-1]))
        hs=[h for h in hs if h>=r-1]
        bounds=[]
        for h in hs:
            g=pure(r,n,h)
            z=np.sort(-np.roots([float(v/g[0]) for v in g[::-1]]).real)
            bounds.append(z)
        print(r,n,"range of scaled first root",round(min(z[0] for z in bounds),4),round(max(z[0] for z in bounds),4),"overlap", np.round(np.min(bounds,axis=0)[1:]/np.max(bounds,axis=0)[:-1],3))
```

