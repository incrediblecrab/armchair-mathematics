```python
from math import comb
from functools import lru_cache as memo
from random import Random
from itertools import combinations
import numpy as np
@memo(None)
def ker(k):
    return [(-1)**(1+k+j)*comb(k-j,j) for j in range(k//2+1)]
def poly(rows,d,aug):
    a=[0]*((d+aug-1)//2+1)
    for s,b in enumerate(rows[:d]):
        for i,v in enumerate(b):
            for j,w in enumerate(ker(d-s+aug-1)):a[i+j]+=v*w*(1 if aug else -1)
    return tuple(a)
def certify(g):
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    import math
    log=[math.log(c) for c in g];s=(log[0]-log[-1])/(len(g)-1)
    l=[v+i*s for i,v in enumerate(log)]
    roots=sorted(np.roots([math.exp(v-max(l)) for v in l[::-1]]),key=lambda z:z.real)
    sign=(-1)**(len(g)-1)
    for a,b in zip(roots,roots[1:]):
        if a.imag or b.imag:break
        u,v=float((a.real+b.real)/2*math.exp(s)).as_integer_ratio();sign=-sign
        if sign*sum(c*u**i*v**(len(g)-1-i) for i,c in enumerate(g))<=0:break
    else:return True
    import sympy as sp
    p=sp.Poly.from_list(list(reversed(g)),sp.Symbol('t'))
    return sum(k for _,k in p.intervals())==p.degree()
# Columns are all coordinate vectors e_i, and e_i + t e_j (1<=t<=m_ij)
# on edges of a forest. In a flat, zero coordinates give one induced
# subforest; the other connected components are balanced trees (Boolean).
def search(n,edges):
    @memo(None)
    def weights(z):
        a=[1]
        for x,m in edges:
            if x&z==x:
                a=[(a[i] if i<len(a) else 0)+(m*a[i-1] if i else 0) for i in range(len(a)+1)]
        return a
    @memo(None)
    def lower(z,b):
        d=z.bit_count()+b
        rows=[[0]*(i//2+1) for i in range(d)]
        w=z
        while True:
            for i,wi in enumerate(weights(z^w)):
                for j in range(b+1):
                    s=w.bit_count()+i+j
                    if s==d:continue
                    f=aug(w,i+j)
                    m=wi*comb(b,j);row=rows[s]
                    for k,v in enumerate(f):row[k]+=m*v
            if not w:break
            w=(w-1)&z
        return rows
    @memo(None)
    def aug(z,b):
        d=z.bit_count()+b
        return poly(lower(z,b),d,1) if d else (1,)
    rows=lower((1<<n)-1,0)
    out=[poly(rows,d,0) for d in range(5,n+1)]
    aug.cache_clear();lower.cache_clear();weights.cache_clear()
    return out
rng=Random(1701);near=(1e100,None);total=0
for rep in range(180):
    n=rng.choice([6,7,8,8,9])
    mode=rng.randrange(3)
    edges=[((1<<i)+(1<<(i-1 if mode==0 else (i-1)//2 if mode==1 else rng.randrange(i))),rng.choice([0,1,2,7,37,1000,10**7,10**13])) for i in range(1,n)]
    for d,g in enumerate(search(n,edges),5):
        total+=1
        if len(g)==3:
            rat=g[1]**2/(4*g[0]*g[2])
            if rat<near[0]:near=(rat,(n,edges,d))
        if not certify(g):
            print("COUNTEREXAMPLE:",n,edges,d,g);raise SystemExit
print("Weighted forest geometries and truncations, exact checks:",total,"no counterexample; least quadratic ratio",near)
```
