```python
from math import comb, prod
from functools import lru_cache
import sympy as sp
from itertools import product, combinations
x=sp.Symbol('x')

# A type is a pair (rank, tuple of (lower type, number of flats of that type)).
types=[]; typeidx={}
def typ(r, counts):
    key=(r,tuple(sorted((k,v) for k,v in counts.items() if v)))
    if key not in typeidx:
        typeidx[key]=len(types); types.append(key)
    return typeidx[key]
pt=typ(0,{})
@lru_cache(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def pg(r,q):
    return typ(r,{pg(j,q):ga(r,j,q) for j in range(r)})
@lru_cache(None)
def ag(r,q):
    if r==0:return pt
    return typ(r,{pt:1, **{ag(j,q):q**(r-j)*ga(r-1,j-1,q) for j in range(1,r)}})
def low(t):
    return types[t][1]+((t,1),)
@lru_cache(None)
def ds(a,b):
    if a==pt:return b
    if b==pt:return a
    c={}
    for i,ni in low(a):
        for j,nj in low(b):
            if i==a and j==b:continue
            k=ds(i,j);c[k]=c.get(k,0)+ni*nj
    return typ(types[a][0]+types[b][0],c)
@lru_cache(None)
def tr(a,k):
    return a if types[a][0]<=k else typ(k,{i:v for i,v in types[a][1] if types[i][0]<k})
@lru_cache(None)
def FH(t):
    r,counts=types[t]
    if not r:return (1,), (1,)
    f=[0]*(r+1);h=[0]*(r+1)
    for i,v in counts:
        d=r-types[i][0]
        s=v*(-1)**(1+d)
        for k,a in enumerate(FH(i)[0]):
            h[k+d]-=s*a
            for j in range(d+1):f[k+j]+=s*a
    return tuple(f),tuple((a+b) for a,b in zip(f,h))[:-1]
def gam(h):
    d=len(h)-1;a=list(h);out=[]
    for i in range(d//2+1):
        v=a[i];out.append(v)
        for j in range(d-2*i+1):a[i+j]-=v*comb(d-2*i,j)
    assert not any(a)
    return out
import numpy as np
def candidate(g):
    if len(g)<3:return False
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    s=max(g)
    roots=np.roots([a/s for a in reversed(g)])
    return any(abs(v.imag)>1e-7*abs(v) for v in roots)
for r in (5,6,7,8):
    for cons in (pg,ag):
        for q in (2,11,101):
            g=gam(FH(cons(r,q))[1])
            print(cons.__name__,r,q,[round(a/g[0],5) for a in g],candidate(g))
```

