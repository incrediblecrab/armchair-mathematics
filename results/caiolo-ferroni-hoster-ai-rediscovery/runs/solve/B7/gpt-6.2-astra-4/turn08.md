```python
from math import comb
from functools import lru_cache
from fractions import Fraction
import sympy as sp
cache=lru_cache(None)
@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def fh(r,s,q):
    # PG on an s-space at infinity plus all affine points (s=r means all of PG).
    if not r:return (1,),(1,)
    f=[0]*(r+1);h=[0]*r
    for j in range(r):
        N={}
        if j==0:N[0]=1
        elif r==s:N[j]=G(r,j,q)
        else:
            if j<=s:N[j]=G(s,j,q)
            for i in range(max(0,j-1+s-(r-1)),min(j-1,s)+1):
                N[i]=q**(r-j+(s-i)*(j-1-i))*G(s,i,q)*G(r-1-s,j-1-i,q)
        for t,m in N.items():
            for i,v in enumerate(fh(j,t,q)[0]):
                v*=m*(-1)**(r-j-1)
                for k in range(r-j):
                    f[i+k]+=v;h[i+k]+=v
                f[i+r-j]+=v
    return f,h
def gam(p):
    d=len(p)-1;g=[]
    for j in range(d//2+1):g.append(p[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
x=sp.Symbol('x')
q=2**40
for r in [5,6,7,8,9,10,11,12]:
    print("r",r)
    for s in range(r):
        g=gam(fh(r,s,q)[1])
        a=[Fraction(q**i*c,g[0]).limit_denominator(10000) for i,c in enumerate(g)]
        print(s,sp.factor(sum(c*x**i for i,c in enumerate(a))),end="; ")
    print()
```

