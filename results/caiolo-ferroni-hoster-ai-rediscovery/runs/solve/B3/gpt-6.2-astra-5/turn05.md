```python
from functools import lru_cache as memo
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np, random
random.seed(1685)
@memo(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@memo(None)
def C(j):
    return [(-1)**k*comb(j-k,k) for k in range(j//2+1)]
# PG pages of external dimensions ds, sharing a k-dimensional vector space;
# additionally h free points, truncate the whole configuration to rank r.
@memo(None)
def G(k,ds,q,h,r):
    a=[(-1)**(r+1)*v for v in C(r-1)]
    for c in range(min(k,r-1)+1):
        for js in product(*(range(min(d,r-1-c)+1) for d in ds)):
            z=sum(js);j=z+c
            if j>=r:continue
            f=ga(k,c,q)*q**((k-c)*z)
            for d,e in zip(ds,js):f*=ga(d,e,q)
            dd=tuple(sorted(d-e for d,e in zip(ds,js) if d>e))
            for u in range(max(0,1-j),min(r-1-j,h)+1):
                n=j+u;fac=(-1)**(n+1)*comb(h,u)*f
                for l,b in enumerate(G(k-c,dd,q,h-u,r-n)):
                    for i,v in enumerate(C(n)):a[l+i]+=fac*b*v
    return tuple(a)
def gap(g):
    v=np.roots([float(Fraction(t,g[0])) for t in reversed(g)])
    if max(abs(x.imag) for x in v)>1e-8:return -1
    v=sorted(abs(i.real) for i in v)
    return min(b/a for a,b in zip(v,v[1:]))
best={}
for trial in range(4000):
    k=random.randint(0,5);ds=tuple(sorted(random.choices(range(1,6),k=random.choice([2,2,2,3,3,4]))))
    q=2**random.choice((1,2,3,5,8,12,16));h=random.choice([0,0,0,1,2,3,8,12,2*q,q**2,q**3,4*q**4,13*q])
    if sum(ds)+k+h<5:continue
    r=random.randint(5,min(14,sum(ds)+k+h))
    g=G(k,ds,q,h,r);sc=gap(g)
    if sc<best.get(r,(float('inf'),))[0]:best[r]=(sc,k,ds,q,h,g)
    if sc<0:break
    G.cache_clear()
for r,(sc,k,ds,q,h,g) in sorted(best.items()):print(r,sc,k,ds,q,h, g if sc<0 else '')
```

