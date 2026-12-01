```python
from math import comb
from functools import lru_cache
import numpy as np
from itertools import product
@lru_cache(None)
def gb(n,k,q):
    if not 0<=k<=n:return 0
    if q==1:return comb(n,k)
    k=min(k,n-k);z=1
    for i in range(1,k+1):z=z*(q**(n+1-i)-1)//(q**i-1)
    return z
@lru_cache(None)
def hprod(a,b,p,q):
    # full product of two subspace lattices, order 1 = Boolean
    r=a+b
    if r==0:return (1,)
    m=lambda i,j:p**comb(i,2)*q**comb(j,2)
    h=[m(a,b)]+[0]*(r-1)
    for i in range(a+1):
        for j in range(b+1):
            d=r-i-j
            if d<2:continue
            w=gb(a,i,p)*gb(b,j,q)*m(a-i,b-j)
            for k,v in enumerate(hprod(i,j,p,q)):
                for t in range(1,d):h[t+k]+=v*w
    return tuple(h)
@lru_cache(None)
def mob(a,b,p,q,r):
    if a+b==r:return p**comb(a,2)*q**comb(b,2)
    return sum((-1)**(r+i+j+1)*gb(a,i,p)*gb(b,j,q)*p**comb(i,2)*q**comb(j,2) for i in range(min(a,r-1)+1) for j in range(min(b,r-1-i)+1))
def hh(a,b,p,q,r):
    if r==a+b:return hprod(a,b,p,q)
    h=[mob(a,b,p,q,r)]+[0]*(r-1)
    for i in range(min(a,r-2)+1):
        for j in range(min(b,r-2-i)+1):
            d=r-i-j
            w=gb(a,i,p)*gb(b,j,q)*mob(a-i,b-j,p,q,d)
            for k,v in enumerate(hprod(i,j,p,q)):
                for t in range(1,d):h[t+k]+=v*w
    return h
def gam(h):
    d=len(h)-1
    g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
def suspect(g):
    if len(g)<3 or g[-1]==0:return False
    # scale variable by geometric mean of absolute root product
    from math import log,exp
    l=(log(g[0])-log(g[-1]))/(len(g)-1)
    cf=[log(z)+i*l for i,z in enumerate(g)]
    roots=np.roots([exp(z-max(cf)) for z in reversed(cf)])
    return any(abs(z.imag)>1e-5*max(abs(z),1e-15) for z in roots)
def scan():
    for r in range(5,16):
        for a,b in [(r,k) for k in (1,2,4,8,r,r+3)]+[(r+2,10),(r//2,r),(r,50),(r,1000),(r,10**6),(r,10**12)]:
            if a+b<r:continue
            for p,q in [(2,1),(7,1),(101,1),(1009,1),(2,2),(7,2),(101,2),(101,7)]:
                if b>100 and q!=1:continue
                g=gam(hh(a,b,p,q,r))
                if suspect(g):
                    print('candidate',r,a,b,p,q,g);return
        print('done',r,flush=True)
scan()
```
