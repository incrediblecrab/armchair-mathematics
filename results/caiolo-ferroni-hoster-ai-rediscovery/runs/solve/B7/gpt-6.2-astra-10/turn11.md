```python
from math import comb
from fractions import Fraction
from functools import lru_cache
import sympy as sp

# From 4.6 and 4.7: H(top) = sum_{F<top} (-1)^(d+1)[d]_x F*(bottom,F).
# In a rank-r paving matroid, rank < r-1 proper flats are Boolean.
# Coatom contributions therefore depend only on coatom sizes.
@lru_cache(None)
def aug(r,n):
    if r==0:return (1,)
    f=[0]*(r+1)
    for j in range(r):
        m=(-1)**(r-j+1)*comb(n,j)
        for k,a in enumerate(aug(j,j)):
            for v in range(r-j+1):f[k+v]+=m*a
    return tuple(f)

def common(r,n):
    p=[0]*r
    for j in range(r-1):
        m=(-1)**(r-j+1)*comb(n,j)
        for k,a in enumerate(aug(j,j)):
            for v in range(r-j):p[k+v]+=m*a
    return p

def gamma(h):
    p=h[:];d=len(h)-1;g=[]
    for i in range(d//2+1):
        a=p[i];g.append(a)
        for j in range(d-2*i+1):p[i+j]-=a*comb(d-2*i,j)
    assert not any(p)
    return g

# Formal vertex of the coatom-size histogram polytope: all (r-1)-subsets
# are covered by hyperplanes of size k. Without the design constraints
# these vertices need not be matroids.
for r,n in [(5,30),(6,60),(7,90),(8,60)]:
    c=common(r,n)
    for k in [r-1,r,2*r,n//2,n-1]:
        C=comb(n,r-1);D=comb(k,r-1)
        g=gamma([D*a+C*b for a,b in zip(c,aug(r-1,k))])
        p=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
        print((r,n,k),'signs',[sp.sign(z) for z in g],
              'real',sum(m for _,m in p.intervals()),'of',p.degree(),
              'gamma1/gamma0',round(g[1]/g[0],3) if g[0] else None)
```
