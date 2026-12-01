```python
from math import comb,log,exp,prod
from functools import lru_cache
import numpy as np
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    if k>n:return 0
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def u(n):return [(-1)**j*comb(n-j,j) for j in range(n//2+1)]
@lru_cache(None)
def row(k,last,counts):
    g=[0]*((k-last)//2+1)
    for i,v,P in counts:
        d=k-i
        for j,c in enumerate(u(d-last)):
            w=v*c*(1 if d%2 else -1)
            for a,y in enumerate(P):g[a+j]+=w*y
    return tuple(g)
@lru_cache(None)
def F(k,q,s=None):
    if not k:return (1,)
    return row(k,False,tuple((i,ga(s or k,i,q),F(i,q)) for i in range(k)))
def G(r,n,h,q,N):
    return row(r,True,tuple((i,ga(n,i,q),F(i,q)) for i in range(r-1))+((r-1,ga(n,r-1,q)-N*ga(h,r-1,q),F(r-1,q)),(r-1,N,F(r-1,q,h))))
def margin(g):
    # Newton-polygon-inspired reciprocal evaluation in log-space, with sign scanning
    a=[log(c) for c in g]; z=[a[i]-a[i+1] for i in range(len(a)-1)]
    def f(t):
        b=[c+i*t for i,c in enumerate(a)];m=max(b)
        return sum((-1)**i*exp(x-m) for i,x in enumerate(b))
    m=min((-1)**(i+1)*f((x+y)/2) for i,(x,y) in enumerate(zip(z,z[1:])))
    if m>0:return m
    A=max(z);B=min(z)
    t=np.linspace(B-5,A+5,200);v=[f(h) for h in t]
    return (-1 if sum(x*y<0 for x,y in zip(v,v[1:]))<len(a)-1 else 0)
best=(2,None)
for r in [5,6,7,9,11,15,19]:
 for q in [1,2,4,16,256]:
    for h in [r,r+1,2*r,3*r]:
     for n in [h+1,h+3,2*h,3*h]:
        a=ga(n,r-1,q)//ga(h,r-1,q)
        for N in [1,a//2,a]: # packing bound; full packing needn't be realizable
            g=G(r,n,h,q,N);b=margin(g)
            if b<best[0]:best=b,(r,n,h,q,N)
            if b<0:print('target',r,n,h,q,N);raise SystemExit
print(best)
```
