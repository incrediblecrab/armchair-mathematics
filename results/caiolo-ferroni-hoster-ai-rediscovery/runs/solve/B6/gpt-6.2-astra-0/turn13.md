```python
from math import comb, log, exp
from functools import cache
from itertools import accumulate
import numpy as np
@cache
def G(n,k,q):
    if k<0 or k>n:return 0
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
def P(n,Q):
    if not n:return (1,)
    return calc([[G(n,i,Q)*v for v in P(i,Q)] for i in range(n)],n,1)
@cache
def rows(h,a,Q,q):
    A=[[G(h,i,Q)*v for v in P(i,Q)] for i in range(h+1)]
    for d in range(h):
        for k in range(min(d,a)+1):
            count=G(a,k,q)*sum((-1)**j*q**comb(j,2)*G(a-k,j,q)*G(h-k-j,d-k-j,Q)
                                for j in range(min(a-k,d-k)+1))
            assert count>=0
            if count:
                C=count*q**(a-k)
                for i,v in enumerate(F(d,k,Q,q)):A[d+1][i]+=C*v
    return A
@cache
def F(h,a,Q,q):return calc(rows(h,a,Q,q),h+1,1)
def gamma(h):
    a=list(h); d=len(a)-1; g=[]
    for i in range(d//2+1):
        v=a[i];g.append(v)
        for j in range(d-2*i+1):a[i+j]-=v*comb(d-2*i,j)
    assert not any(a)
    return g
def margin(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    m=len(g)-1; scale=(log(g[0])-log(g[-1]))/m
    z=np.roots([exp(log(v)+i*scale-log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if any(z.imag):return -max(abs(z.imag)/abs(z.real))
    z=np.sort(z.real);return min(np.diff(z)/abs(z[:-1]))
best={}
for h in range(4,17):
    for a in range(h+1):
        for q in (2,7,101,2**20):
            for m in (1,2,3,7):
                A=rows(h,a,q**m,q)
                for r in range(max(5,h-3),h+2):
                    g=gamma(calc(A,r,0));s=margin(g)
                    if s<0:print("candidate",r,h,a,q,m,g);quit()
                    if s<best.get(r,(2,))[0]:best[r]=(s,(h,a,q,m))
print(sorted(best.items()))
```
