```python
from math import comb
from functools import cache
from itertools import accumulate
import numpy as np
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
# cone with kernel dimension a over GF(q); quotient uniform or projective
@cache
def rows(a,b,q,p,t):
    r=a+b
    A=[[0]*(k+1) for k in range(r)]
    for h in range(a+1):
        for j in range(b+1):
            k=h+j
            if k==r:continue
            u,v=(p,t) if j==b or t=='P' else (1,'P')
            n=G(a,h,q)*q**((a-h)*j)*(G(b,j,p) if t=='P' else comb(p,j) if j<b else 1)
            for i,z in enumerate(F(h,j,q,u,v)):A[k][i]+=n*z
    return A
def calc(A,r,u):
    ds=[0]*(r+u+1)
    for k,row in enumerate(A[:r]):
        for i,v in enumerate(row):
            v*=(-1)**(r-k+1)
            ds[i]+=v
            ds[i+r-k+u]-=v
    return list(accumulate(ds[:-1]))
@cache
def F(a,b,q,p,t):return calc(rows(a,b,q,p,t),a+b,1) if a+b else [1]
def gam(h):
    a=h.copy();d=len(h)-1;g=[]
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
for a in range(1,10):
    for b in range(2,13):
        for q in (2,8,2**12,2**30):
            for p,t in [(1,'P'),(2,'P'),(q,'P'),(8,'P'),(b+1,'U'),(2*b,'U'),(q+1,'U')]:
                if (t=='P' and p>q) or (t=='U' and p<b):continue
                for r in range(5,min(15,a+b)+1):
                    h=calc(rows(a,b,q,p,t),r,0);g=gam(h);s=margin(g)
                    if s<0:
                        print("candidate",a,b,q,p,t,r,g);quit()
                    if s<best.get(r,(2,))[0]:best[r]=(s,(a,b,q,p,t))
for r,(s,params) in best.items():print(r,s,params)
```
