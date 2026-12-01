```python
from math import comb
from functools import cache
import numpy as np, sympy as sp, time
start=time.monotonic()
@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if k in (0,n):return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def path(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
# PG(j-1,Q) at infinity; affine q^s in the affine j-space over Q=q^m.
# s=-1 means there is no affine part.
@cache
def lower(j,s,q,Q):
    if s<0:return [(k,-1,G(j,k,Q)) for k in range(j)]
    out=[(k,-1,G(j,k,Q)) for k in range(j+1)]
    for k in range(j):
        for l in range(min(s,k)+1):
            count=G(s,l,q)*q**(s-l)*sum((-1)**i*q**comb(i,2)*G(s-l,i,q)*G(j-l-i,k-l-i,Q)
                                          for i in range(min(s-l,k-l)+1))
            assert count>=0
            if count:out.append((k,l,count))
    return out
@cache
def gamma(j,s,r,q,Q,e):
    if not r:return (1,)
    p=[0]*((r-e)//2+1)
    for k,l,m in lower(j,s,q,Q):
        h=k+(l>=0)
        if h>=r:continue
        d=r-h;m*=(-1)**(d-1)
        u=gamma(k,l,h,q,Q,0)
        for i,b in enumerate(path(d-e)):
            for t,v in enumerate(u):p[i+t]+=m*b*v
    return tuple(p)
def check(p):
    z=np.roots([c/p[0] for c in p[::-1]])
    if max(abs(z.imag))>1.e-6*max(1.,max(abs(z))) or min(p)<=0:
        X=sp.symbols('x');g=sp.Poly.from_list(list(reversed(p)),gens=X)
        return sum(m*f.count_roots(-sp.oo,0) for f,m in g.sqf_list()[1])==g.degree()
    return True
n=0
for j in range(4,32):
    for q in (2,3,7):
        for m in (1,2,3,6,12):
            Q=q**m
            for s in range(j+1):
                for r in sorted(set((max(5,j//2),max(5,j-2),j+1))):
                    p=gamma(j,s,r,q,Q,1);n+=1
                    if not check(p):
                        print("found",j,s,r,q,Q,p,flush=True)
                        raise SystemExit
        if time.monotonic()-start>160:break
    print(j,n,round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>160:break
```
