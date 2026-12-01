```python
from math import comb, prod
from functools import cache
from itertools import product, accumulate, combinations_with_replacement
import numpy as np
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def calc(A,r,u):
    ds=[0]*(r+u+1)
    for k,row in enumerate(A[:r]):
        for i,v in enumerate(row):
            v*=(-1)**(r-k+1)
            ds[i]+=v
            ds[i+r-k+u]-=v
    return tuple(accumulate(ds[:-1]))
@cache
def rows(fs,h):
    r=sum(a for a,q in fs)+h
    A=[[0]*(k+1) for k in range(r)]
    for js in product(*(range(a+1) for a,q in fs)):
        j=sum(js)
        sub=tuple(sorted((b,q) for b,(a,q) in zip(js,fs) if b))
        n=prod(G(a,b,q) for b,(a,q) in zip(js,fs))
        for d in range(h+1):
            k=j+d
            if k>=r:continue
            cnt=n*(prod(q**b for b,(a,q) in zip(js,fs)) if h>d else 1)
            for i,v in enumerate(F(sub,d)):A[k][i]+=cnt*v
    return A
@cache
def F(fs,h):
    r=sum(a for a,q in fs)+h
    return calc(rows(fs,h),r,1) if r else (1,)
def gam(h):
    a=list(h);d=len(h)-1;g=[]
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
fams=[(a,q) for a in range(1,8) for q in (1,2,7,101,2**20)]
import random
rng=random.Random(137)
for trial in range(2200):
    m=rng.choices([2,3,4],[4,5,1])[0]
    fs=tuple(sorted(rng.choices(fams,k=m)))
    R=1+sum(a for a,q in fs)
    if R>22:continue
    for r in range(max(5,R-4),R+1):
        h=calc(rows(fs,1),r,0);g=gam(h);s=margin(g)
        if s<0:
            print("candidate",fs,r,h,g);quit()
        if s<best.get(r,(2,))[0]:best[r]=(s,fs)
print(sorted(best.items()))
```
