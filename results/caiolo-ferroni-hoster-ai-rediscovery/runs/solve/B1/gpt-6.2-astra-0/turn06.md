```python
from math import comb,factorial
from fractions import Fraction as F
import numpy as np
from functools import lru_cache as memo
@memo(None)
def A(n):
    if n==0:return (1,)
    p=A(n-1)
    return tuple((i+1)*(p[i] if i<len(p) else 0)+(n-i)*(p[i-1] if i>0 else 0) for i in range(n))
def uniform(r,n):
    # normalized by binom(n-1,r-1); n=None gives large-ground-set limit
    h=[1]+[0]*(r-1)
    for j in range(r-1):
        c=comb(r-1,j)*(F(n,n-j) if n is not None else 1)
        for k,v in enumerate(A(j)):
            for i in range(1,r-j):h[i+k]+=c*v
    g=[]
    for i in range((r-1)//2+1):g.append(h[i]-sum(x*comb(r-1-2*j,i-j) for j,x in enumerate(g)))
    return g
def roots(g):
    return np.roots([float(v/g[0]) for v in g][::-1])
def run():
    for r in range(5,32):
        u=uniform(r,None)
        for n in (r,r+1,r+3,2*r,5*r,r*r,100*r):
            v=uniform(r,n)
            for lam in (F(1),F(1,2),F(1,5),F(9,10),F(99,100)):
                w=[F(a)-lam*F(n-r+1,n)*b for a,b in zip(u,v)]
                z=roots(w)
                if max(abs(x.imag/x.real) for x in z)>1.e-5:
                    print("suspect",r,n,lam,w,z);return
    print("none")
run()
```
