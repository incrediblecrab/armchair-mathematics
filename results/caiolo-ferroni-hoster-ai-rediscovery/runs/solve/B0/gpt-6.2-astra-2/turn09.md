```python
from math import comb, prod
from functools import lru_cache as memo
from itertools import product
from fractions import Fraction
import numpy as np
import sympy as sp

@memo(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# Union of projective subspaces with a common rank-c flat, independent
# modulo that flat. Different field sizes are used only for c<=1.
@memo(None)
def chow(c,D,Q):
    r=c+sum(D)
    if not r:return (1,)
    def mu(w,E):
        return Q[0]**comb(w,2)*prod(q**(w*e+comb(e,2)) for q,e in zip(Q,E))
    h=[mu(c,D)]+[0]*(r-1)
    for I in product(*(range(d+1) for d in D)):
        J=tuple(d-i for d,i in zip(D,I))
        count=prod(ga(d,i,q) for d,i,q in zip(D,I,Q))
        for w in range(c+1):
            gap=r-w-sum(I)
            if gap<2:continue
            u=count*ga(c,w,Q[0])*prod(q**((c-w)*i) for q,i in zip(Q,I))*mu(c-w,J)
            for a,v in enumerate(chow(w,I,Q)):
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
def cert(g):
    n=len(g)-1
    z=sorted(np.roots([c/g[0]*(g[0]/g[-1])**(i/n) for i,c in reversed(list(enumerate(g)))]),key=lambda x:x.real)
    scale=(g[0]/g[-1])**(1/n)
    if all(abs(a.imag)<1e-6*abs(a.real) for a in z):
        div=[Fraction(float(scale*(a.real+b.real)/2)) for a,b in zip(z,z[1:])]
        def sg(f):
            v=0
            for i,c in enumerate(g[::-1]):v=v*f.numerator+c*f.denominator**i
            return (v>0)-(v<0)
        if [sg(f) for f in div]==[(-1)**(n-1-i) for i in range(n-1)]:
            return True
    f=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
    return sum(k*v.count_roots(-sp.oo,0) for v,k in f.sqf_list()[1])==n
tot=0
for Q in [(2,2),(2,19),(2,1024),(257,257),(3,3,3),(2,7,256),(2,256,256),(16,16,16)]:
    for c in (range(1,6) if len(set(Q))==1 else [1]):
        for D in product(*(range(1,10 if len(Q)==2 else 5) for _ in Q)):
            if not 5<=sum(D)+c<=17:continue
            h=chow(c,D,Q);g=gamma(h);tot+=1
            if not cert(g):
                print("counterexample",c,D,Q,h,g,flush=True);raise SystemExit
    print(Q,tot,flush=True)
```
