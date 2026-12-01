```python
from functools import lru_cache
from math import comb
from fractions import Fraction
import numpy as np
from random import Random

@lru_cache(None)
def kernel(k):
    return [(-1)**(1+k+j)*comb(k-j,j) for j in range(k//2+1)]
def poly(rows,d,aug):
    a=[0]*((d+aug-1)//2+1)
    for s,b in enumerate(rows[:d]):
        for i,v in enumerate(b):
            for j,w in enumerate(kernel(d-s+aug-1)):
                a[i+j]+=v*w*(1 if aug else -1)
    return tuple(a)

def certify(g):
    if len(g)<3:return True
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    roots=np.roots([float(v/max(g)) for v in reversed(g)])
    roots.sort()
    sign=(-1)**(len(g)-1)
    for a,b in zip(roots,roots[1:]):
        if a.imag or b.imag:break
        u,v=float((a+b)/2).as_integer_ratio()
        sign=-sign
        if sign*sum(c*u**i*v**(len(g)-1-i) for i,c in enumerate(g))<=0:break
    else:return True
    import sympy as sp
    p=sp.Poly.from_list(list(reversed(g)),sp.Symbol('t'))
    return sum(k for _,k in p.intervals())==p.degree()

# In PG(n-1,q) keep the points whose last nonzero coordinate is in the mask.
# Pivot positions of a j-flat have Schubert-cell size q^sum(i_h-h).
@lru_cache(None)
def sub(n,mask,q):
    if not n:return {(0,0):1}
    c=sub(n-1,mask%2**(n-1),q).copy()
    keep=mask>>(n-1)
    for (j,m),count in list(c.items()):
        s=(j+1,m+(keep<<j))
        c[s]=c.get(s,0)+q**(n-1-j)*count
    return c
@lru_cache(None)
def levels(n,mask,q):
    rows=[[0]*(s//2+1) for s in range(n)]
    for (s,m),cnt in sub(n,mask,q).items():
        if s==n or (s and not(m>>(s-1))):continue
        row=rows[s]
        for j,v in enumerate(aug(s,m,q)):row[j]+=cnt*v
    return rows
@lru_cache(None)
def aug(n,m,q):
    return poly(levels(n,m,q),n,1) if n else (1,)

rng=Random(1393)
total=0;bad=None;near=(999,None)
for q in (2,3,7,31,1009):
    for n in range(5,13):
        for lower in (range(1<<(n-1)) if n<=9 else [rng.randrange(1<<(n-1)) for _ in range(60)]):
            m=(1<<(n-1))+lower
            rows=levels(n,m,q)
            for d in range(5,n+1):
                g=poly(rows,d,0)
                if len(g)==3:
                    rat=g[1]**2/(4*g[0]*g[2])
                    if rat<near[0]:near=(rat,(n,m,q,d,g))
                total+=1
                if not certify(g):bad=(n,m,q,d,g);break
            if bad:break
        if bad:break
    sub.cache_clear();levels.cache_clear();aug.cache_clear()
    if bad:break
print("Projective flag-layer restrictions and truncations, exact checks:",total,"bad:",bad,"least quadratic ratio:",near)
```
