```python
from functools import lru_cache as memo
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np, random
random.seed(173)
@memo(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@memo(None)
def C(j):
    return [(-1)**k*comb(j-k,k) for k in range(j//2+1)]
# Each page (m,q) has rank m+1 in the book or m in a direct sum.
@memo(None)
def G(book,pages,r):
    a=[(-1)**(r+1)*v for v in C(r-1)]
    for central in range(book+1):
        for js in product(*(range(min(m,r-1)+1) for m,q in pages)):
            j=sum(js)+central
            if not 0<j<r:continue
            f=(-1)**(j+1)
            for d,(m,q) in zip(js,pages):
                f*=ga(m,d,q)*(q**d if book and not central else 1)
            pp=tuple((m-d,q) for d,(m,q) in zip(js,pages) if m>d)
            B=G(book-central,pp,r-j)
            for h,b in enumerate(B):
                for i,c in enumerate(C(j)):a[h+i]+=f*b*c
    return tuple(a)
def gap(g):
    v=np.roots([float(Fraction(t,g[0])) for t in reversed(g)])
    if max(abs(x.imag) for x in v)>1e-8:return -1
    v=sorted(abs(i.real) for i in v)
    return min(b/a for a,b in zip(v,v[1:]))
best={}
for trial in range(1650):
    dims=random.choices([1,2,3,4,5],weights=[5,4,4,2,1],k=random.choice([2,2,3,3,4]))
    if not 5<=sum(dims)+1<=14:continue
    pages=tuple(sorted((d,2**random.choice([1,2,3,5,9,16])) for d in dims))
    r=random.randint(5,sum(dims)+1)
    g=G(1,pages,r);sc=gap(g)
    if sc<best.get(r,(float('inf'),))[0]:best[r]=(sc,pages,g)
    if sc<0:break
    if trial%50==0:G.cache_clear()
for r,(sc,p,g) in sorted(best.items()):print(r,sc,p, g if sc<0 else '')
```
