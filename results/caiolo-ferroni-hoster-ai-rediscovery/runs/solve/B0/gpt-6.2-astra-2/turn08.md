```python
from math import comb, prod
from functools import lru_cache as memo
from itertools import product
import numpy as np
import sympy as sp

@memo(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# A book is a parallel connection of projective geometries at a common point.
# With book=0 the same tuple represents a direct sum instead.
@memo(None)
def chow(D,Q,book):
    r=sum(D)+book
    if not r:return (1,)
    m=lambda E,b:prod(q**comb(e+b,2) for e,q in zip(E,Q))
    h=[m(D,book)]+[0]*(r-1)
    for I in product(*(range(d+1) for d in D)):
        J=tuple(d-i for d,i in zip(D,I))
        count=prod(ga(d,i,q) for d,i,q in zip(D,I))
        for b in range(book+1):
            gap=r-sum(I)-b
            if gap<2:continue
            u=count*m(J,book-b)
            if book and not b:u*=prod(q**i for i,q in zip(I,Q))
            for a,v in enumerate(chow(I,Q,b)):
                for j in range(1,gap):h[a+j]+=u*v
    assert h==h[::-1]
    return tuple(h)

def gamma(h):
    a=list(h); d=len(a)-1;g=[]
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1):a[i+j]-=g[-1]*comb(d-2*i,j)
    assert not any(a)
    return g
def score(g):
    z=np.roots([c/g[0]*(g[0]/g[-1])**(i/(len(g)-1)) for i,c in reversed(list(enumerate(g)))])
    if any(abs(a.imag)>abs(a.real)*1e-5 for a in z):return -1
    z=sorted(z.real);return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(1.,None); tot=0
for Q in [(2,2),(2,19),(2,1024),(257,257),(3,3,3),(2,7,256),(2,256,256),(16,16,16)]:
    for D in product(*(range(1,12 if len(Q)==2 else 7) for _ in Q)):
        if not 5<=sum(D)+1<=18:continue
        h=chow(D,Q,1); g=gamma(h);z=score(g);tot+=1
        if z<best[0]:best=z,(D,Q)
        if z<0:
            f=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
            print("suspect",D,Q,h,f.count_roots(-sp.oo,0));raise SystemExit
    print(Q,tot,best,flush=True)
```

