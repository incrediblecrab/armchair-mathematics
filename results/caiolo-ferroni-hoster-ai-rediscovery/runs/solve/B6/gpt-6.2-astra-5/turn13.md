```python
from math import comb, log10
from functools import lru_cache
import sympy as S
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def row(k,last,counts):
    g=[0]*((k-last)//2+1)
    for i,v,P in counts:
        d=k-i
        for j in range((d-last)//2+1):
            w=(-1)**(d+j+1)*v*comb(d-last-j,j)
            for a,y in enumerate(P):g[a+j]+=w*y
    return tuple(g)
@lru_cache(None)
def F(k,q,s=None):
    if not k:return (1,)
    return row(k,False,[(i,ga(s or k,i,q),F(i,q)) for i in range(k)])
def G(r,n,h,q,N):
    return row(r,True,[(i,ga(n,i,q),F(i,q)) for i in range(r-1)]+[(r-1,ga(n,r-1,q)-N*ga(h,r-1,q),F(r-1,q)),(r-1,N,F(r-1,q,h))])
x=S.symbols('x')
for r,n,h,q in [(11,66,33,256),(11,22,11,16),(7,14,7,2),(5,10,5,16)]:
    cap=ga(n,r-1,q)//ga(h,r-1,q)
    for typ,N in [('half',cap//2),('MRD',q**((n-h)*(r-1))),('cap',cap)]:
        g=G(r,n,h,q,N)
        slopes=[round(log10(g[i])-log10(g[i+1]),3) for i in range(len(g)-1)]
        p=S.Poly.from_list(g[::-1],x).primitive()[1]
        print((r,n,h,q),typ,slopes,'negative roots',p.count_roots(-S.oo,0),flush=True)
```
