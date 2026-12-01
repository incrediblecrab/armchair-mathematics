```python
from math import comb
from functools import lru_cache
import numpy as np
from fractions import Fraction
import sympy as sp

# H* by last flat, storing evaluations at negative points if needed.
def calc(d,n,r,q):
    @lru_cache(None)
    def gb(a,i):
        if not 0<=i<=a:return 0
        if i==0:return 1
        return gb(a-1,i-1)+(q**i)*gb(a-1,i)
    @lru_cache(None)
    def mu(a,b,k): # abs mu of rank-k truncation of PG_a x B_b
        if k==0:return 1
        if k==a+b:return q**comb(a,2)
        return sum((-1)**(k-1-i-j)*gb(a,i)*q**comb(i,2)*comb(b,j) for i in range(min(a,k-1)+1) for j in range(min(b,k-1-i)+1))
    @lru_cache(None)
    def H(a,b,k):
        if k==0:return [1]
        h=[mu(a,b,k)]+[0]*(k-1)
        for i in range(min(a,k-2)+1):
          for j in range(min(b,k-2-i)+1):
            c=gb(a,i)*comb(b,j)*mu(a-i,b-j,k-i-j)
            v=H(i,j,i+j)
            for s,z in enumerate(v):
              for t in range(1,k-i-j):h[s+t]+=c*z
        return h
    return H(d,n,r)
def gam(h):
    g=[];d=len(h)-1
    for i in range(d//2+1):
        g.append(h[i]-sum(z*comb(d-2*j,i-j) for j,z in enumerate(g)))
    return g
def check(g):
    if min(g)<=0:return False
    # scale variable to equalize endpoint coefficients
    from math import log,exp
    k=len(g)-1; a=(log(g[0])-log(g[-1]))/k
    cf=[exp(log(z)-log(g[0])+i*a) for i,z in enumerate(g)]
    return max(abs(np.roots(cf[::-1]).imag))<1e-5
hits=[]
for r in (7,11,15,20):
 for d in (r-3,r,r+3):
  for q in (2,7,101):
   for s in (1,2,4,r//2):
    n=q**s
    if d+n<r:continue
    g=gam(calc(d,n,r,q))
    if not check(g):
        x=sp.Symbol('x')
        p=sp.Poly.from_list(g[::-1],x)
        if p.count_roots(-sp.oo,0)<p.sqf_part().degree():
            hits.append((d,n,r,q))
            print('FOUND',hits[-1],g,flush=True)
            raise SystemExit
print('no hits',flush=True)
```

