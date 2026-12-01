```python
from math import comb,log,exp
from fractions import Fraction as Q
from functools import lru_cache
import sympy as sp

@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

def endpoint(n,r,q,z):
    # All PG flats of rank >=2 remain. Average the flag counts in each rank,
    # after retaining a fraction z of the points, then truncate to rank r.
    G=[[1],[z]]
    for k in range(2,r+1):
        last=k==r; g=[0]*((k-last)//2+1)
        for i in range(k):
            d=k-i;v=ga(n if last else k,i,q)
            for j in range((d-last)//2+1):
                w=(-1)**(d+j+1)*v*comb(d-last-j,j)
                for a,c in enumerate(G[i]):g[a+j]+=w*c
        G.append(g)
    return G[-1]

def test(g):
    if min(g)<=0:return -2
    a=[log(c) for c in g];z=[a[i]-a[i+1] for i in range(len(a)-1)]
    def f(t):
        b=[c+i*t for i,c in enumerate(a)];m=max(b)
        return sum((-1)**i*exp(x-m) for i,x in enumerate(b))
    m=min((-1)**(i+1)*f((x+y)/2) for i,(x,y) in enumerate(zip(z,z[1:])))
    if m>0:return m
    t=sp.Symbol('t');P=sp.Poly.from_list(g[::-1],t).sqf_part()
    return 0 if P.count_roots(-sp.oo,0)==P.degree() else -1
best=(2,None)
for r in [5,6,7,9,11,13,16,19,23]:
 for n in [r,r+1,r+5]:
  for q in [2,3,7,31,257,65537]:
   a=endpoint(n,r,q,0);b=endpoint(n,r,q,1)
   for z in [Q(2,q+1),Q(3,q+2),Q(n,n+q),Q(1,2),Q(1)]:
    if z<Q(2,q+1):continue
    g=[x+(y-x)*z for x,y in zip(a,b)];v=test(g)
    if v<best[0]:best=v,(r,n,q,z)
    if v<0:print('target',best);raise SystemExit
print(best)
```
