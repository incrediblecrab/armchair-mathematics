```python
from math import comb, log, exp
from fractions import Fraction
from functools import cache
from itertools import accumulate
import numpy as np
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def calc(A,r,aug):
    ds=[0]*(r+aug+1)
    for k,row in enumerate(A):
        for i,v in enumerate(row):
            z=v*(-1)**(r-k+1);ds[i]+=z;ds[i+r-k+aug]-=z
    return tuple(accumulate(ds[:-1]))
@cache
def F(n,r,q):
    if r==0:return (1,)
    return calc([[G(n,i,q)*v for v in F(i,i,q)] for i in range(r)],r,1)
@cache
def H(n,r,q):
    return calc([[G(n,i,q)*v for v in F(i,i,q)] for i in range(r)],r,0)
def gam(h):
    a=list(h); d=len(h)-1; out=[]
    for i in range(d//2+1):
        v=a[i];out.append(v)
        for j in range(d-2*i+1):a[i+j]-=v*comb(d-2*i,j)
    assert not any(a)
    return out
def margin(g):
    if min(g)<=0:return -2
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    m=len(g)-1;scale=(log(g[0])-log(g[-1]))/m
    z=np.roots([exp(log(v)+i*scale-log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if any(z.imag):return -max(abs(z.imag)/abs(z.real))
    z=np.sort(z.real);return min(np.diff(z)/abs(z[:-1]))
best={}
for r in range(5,18):
    for q in (1,2,11,1024,2**20):
        for m in set([r,r+1,2*r]):
            for n in set([m+2,2*m,3*m]):
                h=gam(H(n,r,q)); den=G(m,r-1,q); mx=G(n,r-1,q)
                delta=gam([u-den*v for u,v in zip(F(m,r-1,q),F(r-1,r-1,q))])
                for mult in [mx, mx*99//100, mx//2, mx//5, q**((n-m)*(r-1))*den]+[mx-mx//max(1,q**k) for k in range(1,2*r)]:
                    g=[den*x+mult*y for x,y in zip(h,delta)];s=margin(g)
                    if s<0:print("candidate",r,n,m,q,mult,mx,den,g,flush=True);quit()
                    if s<best.get(r,(2,))[0]:best[r]=(s,(n,m,q,mult==mx))
print(sorted(best.items()))
```
