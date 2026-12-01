```python
from math import comb
from functools import cache
from itertools import accumulate
import numpy as np
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def pts(n,q):return (q**n-1)//(q-1)
@cache
def spanning(n,s,q):
    if s<n or s>pts(n,q):return 0
    return comb(pts(n,q),s)-sum(G(n,i,q)*spanning(i,s,q) for i in range(n))
def calc(rows,r,u):
    ds=[0]*(r+u+1)
    for k,row in enumerate(rows[:r]):
        for i,v in enumerate(row):
            v*=(-1)**(r-k+1)
            ds[i]+=v
            ds[i+r-k+u]-=v
    return tuple(accumulate(ds[:-1]))
@cache
def Bool(r):
    if not r:return (1,)
    return calc([[comb(r,k)*v for v in Bool(k)] for k in range(r)],r,1)
@cache
def rows(n,m,q):
    R=min(n+m,pts(n,q))
    a=[[0]*(k+1) for k in range(R)]
    for k in range(R):
        num=sum(G(n,j,q)*spanning(j,k,q) for j in range(max(0,k-m+1),min(k,n)+1))
        for i,v in enumerate(Bool(k)):a[k][i]+=num*v
    for j in range(n):
        k=j+m
        if pts(j,q)<k or k>=R:continue
        for i,v in enumerate(F(j,m,q)):a[k][i]+=G(n,j,q)*v
    return a
@cache
def F(n,m,q):
    r=min(n+m,pts(n,q))
    return calc(rows(n,m,q),r,1) if r else (1,)
def gam(h):
    a=list(h); d=len(h)-1;g=[]
    for i in range(d//2+1):
        v=a[i];g.append(v)
        for j in range(d-2*i+1):a[i+j]-=v*comb(d-2*i,j)
    assert not any(a)
    return g
def margin(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    z=np.roots([v/max(g) for v in reversed(g)])
    if any(z.imag):return -max(abs(z.imag)/abs(z.real))
    z=np.sort(z.real);return min(np.diff(z)/abs(z[:-1]))
best={}
for q in (2,3,7,31,1024,2**24):
    for n in range(2,15):
        for m in range(1,11):
            a=rows(n,m,q)
            for r in range(5,min(n+m,pts(n,q),18)+1):
                h=calc(a,r,0);g=gam(h);s=margin(g)
                if s<0:
                    print("candidate",r,n,m,q,h,g);quit()
                if s<best.get(r,(2,))[0]:best[r]=(s,(n,m,q))
print(sorted(best.items()))
```
