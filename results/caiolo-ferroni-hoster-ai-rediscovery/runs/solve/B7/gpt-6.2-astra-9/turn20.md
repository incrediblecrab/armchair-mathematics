```python
from math import comb, log, exp
from functools import lru_cache
import random, numpy as np
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def f(n,r,q):
    if not r:return (1,)
    h=[0]*(r+2)
    for k in range(r):
        gap=r-k;w=ga(n,k,q)*(-1)**(gap+1)
        for j,c in enumerate(f(k,k,q)):h[j]+=w*c;h[j+gap+1]-=w*c
    a=0
    for j in range(r+1):a+=h[j];h[j]=a
    return tuple(h[:-1])
@lru_cache(None)
def gam(n,r,q):
    h=list(f(n,r,q));g=[]
    for k in range(r//2+1):
        g.append(h[k])
        for j in range(r-2*k+1):h[k+j]-=g[-1]*comb(r-2*k,j)
    assert h==[0]*len(h)
    return g
def score(g):
    z=(log(g[0])-log(g[-1]))/(len(g)-1)
    w=np.roots([exp(log(v)-log(g[0])+k*z) for k,v in enumerate(g)][::-1])
    if max(abs(x.imag)/abs(x) for x in w)>1e-6:return -1
    a=sorted(-x.real for x in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
rr=random.Random(44);best=1
for it in range(12000):
    r=rr.randint(5,18);n=rr.randint(r,r+18);q=rr.choice([2,4,16,256,65536]);s=r-1
    hs=rr.choices(range(s,n),k=3)
    weights=rr.choices([1,2,100,q,q**2,q**r],k=3)
    N=ga(n,s,q)
    hsnum=[ga(h,s,q) for h in hs]
    from math import prod
    c=prod(hsnum)
    g=[-c*sum(weights)*a for a in gam(n,s,q)]
    for h,H,w in zip(hs,hsnum,weights):
        for j,a in enumerate(gam(h,s,q)):g[j]+=N*(c//H)*w*a
    v=score(g)
    if v<best:best=v;ex=n,r,q,hs,weights
    if v<0:break
print("formal q-paving mixtures screened",it+1,"closest",best,ex)
```

