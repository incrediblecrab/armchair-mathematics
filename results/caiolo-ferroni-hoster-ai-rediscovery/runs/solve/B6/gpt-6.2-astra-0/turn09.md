```python
from math import comb
from functools import cache
from itertools import accumulate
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
def F(i,j,q):
    r=i+j
    if not r:return (1,)
    A=[[0]*(k+1) for k in range(r)]
    for a in range(i+1):
        for b in range(j+1):
            if a+b==r:continue
            cnt=G(i,a,q)*comb(j,b)
            for s,v in enumerate(F(a,b,q)):A[a+b][s]+=cnt*v
    return calc(A,r,1)
def gam(h):
    a=list(h); d=len(h)-1;g=[]
    for i in range(d//2+1):
        v=a[i];g.append(v)
        for j in range(d-2*i+1):a[i+j]-=v*comb(d-2*i,j)
    assert not any(a)
    return g
def margin(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    from math import log,exp
    m=len(g)-1
    scale=(log(g[0])-log(g[-1]))/m
    z=np.roots([exp(log(v)+i*scale-log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if any(z.imag):return -max(abs(z.imag)/abs(z.real))
    z=np.sort(z.real);return min(np.diff(z)/abs(z[:-1]))
best={}
for q in (2,17,257,2**30):
    for n in range(3,16):
        for m in set([1,2,4,8,16,128]+[int(q**(z/3)) for z in range(1,16)]):
            rmax=min(17,n+m)
            A=[[0]*(k+1) for k in range(rmax)]
            for k,row in enumerate(A):
                for i in range(max(0,k-m),min(n,k)+1):
                    cnt=comb(m,k-i)*G(n,i,q)
                    for j,v in enumerate(F(i,k-i,q)):row[j]+=cnt*v
            for r in range(5,rmax+1):
                g=gam(calc(A,r,0));s=margin(g)
                if s<0:print("candidate",r,n,m,q,g);quit()
                if s<best.get(r,(2,))[0]:best[r]=(s,(n,m,q))
print(sorted(best.items()))
```
