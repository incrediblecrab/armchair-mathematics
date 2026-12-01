```python
from math import comb, log, exp
from functools import lru_cache
import numpy as np
import sympy as sp

# W[n][k] = number of corank-k flats in the rank-n Dowling geometry
# of a cyclic group of order m. Every contraction is a Dowling geometry.
# Chains with prescribed ranks can thus be counted from just W.
def dowling(R,m):
    W=[[1]]
    for n in range(1,R+1):
        a=W[-1]+[0]
        W.append([(a[k-1] if k else 0)+(1+m*k)*a[k] for k in range(n+1)])
    return W

def one(W,n,r,aug):
    L=1<<(r-1)
    f=[1]*L
    for s in range(1,L):
        j=s.bit_length()
        u=s^(1<<(j-1))
        f[s]=f[u]*W[n-u.bit_length()][n-j]
    for j in range(r-1):
        k=1<<j
        for a in range(k,L,2*k):
            for i in range(a,a+k): f[i]-=f[i-k]
    g=[0]*((r-1+aug)//2+1)
    for t in range(1<<(r-2+aug)):
        if not t&(t>>1):g[t.bit_count()]+=f[L-1-t]
    return g

def test(g):
    k=len(g)-1
    if not g[-1]: return test(g[:-1])
    if k<=1:return 1.
    scale=(log(g[0])-log(g[-1]))/k
    u=sorted(-z.real*exp(scale) for z in np.roots([
        exp(log(v)-log(g[0])+i*scale) for i,v in reversed(list(enumerate(g)))]))
    if min(u)>0 and all((-1)**j*sum(c*(-m)**i*n**(k-i) for i,c in enumerate(g))>0
                    for j,(a,b) in enumerate(zip(u,u[1:]),1)
                    for m,n in [((a*b)**.5).as_integer_ratio()]):
        return min((b-a)/(a+b) for a,b in zip(u,u[1:]))
    if sum(m for _,m in sp.Poly.from_list(g[::-1],sp.Symbol('x')).intervals())<k:return -1
    return 0
best=(2,None); N=0
for m in [1,2,3,7,32,919,10**8]:
    W=dowling(50,m)
    for n in [6,8,10,12,15,20,50]:
        for r in range(5,min(n,15)+1):
            for aug in (0,1):
                g=one(W,n,r,aug)
                s=test(g);N+=1
                if s<best[0]:best=s,(n,m,r,aug)
                if s<0:print("FOUND",n,m,r,aug,g);quit()
print("Certified real:",N,"best:",best)
```
