```python
from math import comb
from functools import cache
import sympy as sp

@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    if k<0 or k>n:return 0
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

@cache
def F(n,r,q):
    if r==0:return (1,)
    f=[0]*(r+1)
    for i in range(r):
        N=(-1)**(r-i+1)*G(n,i,q)
        for k,b in enumerate(F(i,i,q)):
            for j in range(k,k+r-i+1):f[j]+=N*b
    return tuple(f)

def packing(n,r,s,q):
    t=r-1
    T=G(n,t,q);c=G(s,t,q)
    return [T*x-c*y for x,y in zip(F(s,t,q),F(n,t,q))]
def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    return g
x=sp.Symbol("x")
for n,r,s,q in [(27,9,26,257),(49,11,22,257),(35,11,22,257),(65,15,30,17),(39,7,12,2),(39,11,12,2),(21,13,16,2**20)]:
    g=gamma(packing(n,r,s,q))
    pp=sp.Poly.from_list(g[::-1],x).primitive()[1]
    # Rational isolating intervals using Descartes's rule; count with multiplicity
    num=sum(m for _,m in pp.intervals())
    print((n,r,s,q),"degree",pp.degree(),"real",num,"negative coeff",min(g)<0,flush=True)
```
