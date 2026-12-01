```python
from functools import lru_cache
from math import comb,log,exp
import time,random,numpy as np
# Ground set: the points of PG(r-1,q) whose last nonzero coordinate is in D.
# Flat = span with pivot set I whose largest pivot is retained in D.
# Aggregate subspaces with the same induced layer pattern using a DP.
@lru_cache(None)
def flats(q,D):
    z={():1}
    for i,b in enumerate(D):
        a=z.copy()
        for u,w in z.items():
            v=u+(b,)
            a[v]=a.get(v,0)+q**(i-len(u))*w
        z=a
    return tuple((u,w) for u,w in z.items() if not u or u[-1])
@lru_cache(None)
def hf(q,D):
    r=len(D)
    if not r:return (1,), (1,)
    f=[0]*(r+1);h=[0]*r
    for u,w in flats(q,D):
        j=len(u);d=r-j
        if d==0:continue
        z=w*(-1)**d
        for i,v in enumerate(hf(q,u)[0]):
            if i+d<r:h[i+d]+=v*z
            for k in range(d+1):f[i+k]-=v*z
    h=tuple(a+b for a,b in zip(h,f))
    assert h==h[::-1]
    return tuple(f),h
def gamma(h):
    a=list(h); d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1): a[i+j]-=g[-1]*comb(d-2*i,j)
    assert not any(a)
    return tuple(g)
def gap(g):
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=np.roots([exp(log(c)-log(g[0])+i*s) for i,c in reversed(list(enumerate(g)))])
    if max(abs(z.imag)/abs(z))>1.e-6:return -1
    z.sort();return min(z[:-1]/z[1:]-1)
rng=random.Random(78231);best=1e6;t=time.monotonic()
for it in range(15000):
    r=rng.randint(5,14);D=tuple(rng.randrange(2) for _ in range(r-1))+(1,)
    q=rng.choice([2,4,8,64,1024,65536])
    v=gap(gamma(hf(q,D)[1]))
    if v<best:best,rec=v,(q,D)
    if v<0 or time.monotonic()-t>90:break
    if it%1000==999:flats.cache_clear()
print("tested",it+1,"min gap",best,rec)
```
