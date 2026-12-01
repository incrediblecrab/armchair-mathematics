```python
from math import comb
from fractions import Fraction
from functools import lru_cache
import sympy as sp
def recur(A,r):
    h=[0]*r;f=[0]*(r+1)
    for k,row in enumerate(A):
        sg=(-1)**(r-k+1)
        for i,v in enumerate(row):
            for j in range(r-k):h[i+j]+=sg*v
            f[r-k+i]+=sg*v
    for i,b in enumerate(h):f[i]+=b
    return tuple(f),tuple(h)
@lru_cache(None)
def boolean(j):
    if not j:return (1,)
    return recur([[comb(j,k)*v for v in boolean(k)] for k in range(j)],j)[0]
@lru_cache(None)
def vec(r,n,s):
    A=[[comb(n,k)*v*comb(s,r-1) for v in boolean(k)] for k in range(r-1)]
    f=recur([[comb(s,k)*v for v in boolean(k)] for k in range(r-1)],r-1)[0]
    A.append([comb(n,r-1)*v for v in f])
    _,h=recur(A,r)
    g=[]
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(b*comb(r-1-2*j,i-j) for j,b in enumerate(g)))
    return g
# Normalize by C(s,r-1) C(n,r-1). Small s, n=s+1 through large s,n:
# can an interpolation certificate give a universal negative point?
for r in [5,6,7,8,9,10]:
    print("r",r,flush=True)
    for n,s in [(r,r-1),(100,r-1),(100,12),(100,99),(10**6,10**6-1)]:
        v=vec(r,n,s)
        print(n,s, [round(x/v[0],3) for x in v])
    for den in ([2,3,4,5,8] if r<7 else []):
        u,vv=sp.symbols('u v')
        f=lambda s,n: -sum(x*(-1)**i*den**((r-1)//2-i) for i,x in enumerate(vec(r,n,s)))
        # Coordinates s=r-1+u,n=s+1+v. Exact expansions in binomial basis.
        coeff=[]
        for i in range(2*r+1):
            for j in range(r+1):
                if i+j>2*r-2:continue
                a=sum((-1)**(i-l+j-k)*comb(i,l)*comb(j,k)*f(r-1+l,r+l+k)
                      for l in range(i+1) for k in range(j+1))
                if a:coeff.append((i,j,a))
        print(den,"negative coefficients",sum(a<0 for i,j,a in coeff),"constant",coeff[0])
```
