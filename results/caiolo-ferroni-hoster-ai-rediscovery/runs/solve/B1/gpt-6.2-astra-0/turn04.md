```python
from functools import lru_cache as memo
from math import comb
import numpy as np
from fractions import Fraction
import sympy as sp

def solve(d,n,q,p,r): # rank r truncation of PG(d,q) times PG(n,p); p=1 means Boolean
    @memo(None)
    def gs(D,k,Q):
        if k==0 or k==D:return 1
        if Q==1:return comb(D,k)
        return gs(D-1,k-1,Q)+Q**k*gs(D-1,k,Q)
    @memo(None)
    def mu(D,N,R):
        if R==0:return 1
        return sum((-1)**(R-1-i-j)*gs(D,i,q)*gs(N,j,p)*q**comb(i,2)*p**comb(j,2)
                   for i in range(min(D,R-1)+1) for j in range(min(N,R-1-i)+1))
    @memo(None)
    def H(D,N,R):
        if not R:return (1,)
        h=[mu(D,N,R)]+[0]*(R-1)
        for i in range(min(D,R-2)+1):
            for j in range(min(N,R-2-i)+1):
                c=gs(D,i,q)*gs(N,j,p)*mu(D-i,N-j,R-i-j)
                for k,v in enumerate(H(i,j,i+j)):
                    for l in range(1,R-i-j): h[k+l]+=c*v
        return tuple(h)
    h=H(d,n,r)
    g=[]
    for i in range((r-1)//2+1):g.append(h[i]-sum(x*comb(r-1-2*j,i-j) for j,x in enumerate(g)))
    return h,g

def check(g):
    if len(g)<3:return False
    scale=float(Fraction(g[0],g[1]))
    a=[float(Fraction(v*g[0]**(i-1),g[1]**i)) if i else 1 for i,v in enumerate(g)]
    roots=np.roots(a[::-1])
    if max(abs(x.imag/x.real) for x in roots)>1.e-6:
        pol=sp.Poly.from_list(g[::-1],sp.Symbol('t')).sqf_part()
        return pol.count_roots(-sp.oo,sp.oo)<pol.degree()
    return False

def run():
    for r in range(5,20):
        for d in (r-2,r,r+2):
            for q in (2,11,101):
                for n in (1,2,7,r,2*r,q,q*q,q**max(1,d-r+2),q**(d//2)):
                    if d+n<r:continue
                    h,g=solve(d,n,q,1,r)
                    if check(g):
                        print("found",r,d,q,n,1,h,g);return
            for n in (2,r//2,r):
                for q,p in ((3,2),(11,2),(101,2),(101,11),(101,101)):
                    h,g=solve(d,n,q,p,r)
                    if check(g):
                        print("found",r,d,q,n,p,h,g);return
        print("done",r,flush=True)
run()
```
