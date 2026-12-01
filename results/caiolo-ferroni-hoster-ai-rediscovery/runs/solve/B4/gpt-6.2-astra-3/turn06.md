```python
from functools import cache
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np, sympy as sp, time

# Restrict PG(r-1,q) to the points whose last nonzero coordinate
# lies in a selected block. Blocks alternate; the final block is selected.
@cache
def gaussian(n,j,q):
    if j==0 or j==n:return 1
    return gaussian(n-1,j-1,q)+q**j*gaussian(n-1,j,q)
@cache
def path(d):
    return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def lower(blocks,q):
    L=len(blocks)
    for js in product(*(range(n+1) for n in blocks)):
        if js==blocks:continue
        key=[]; last=-1; m=1; gaps=0
        for i,(n,j) in enumerate(zip(blocks,js)):
            if j:
                bit=(L-i)%2
                if bit==last:key[-1]+=j
                else:key.append(j);last=bit
                m*=gaussian(n,j,q)*q**(j*gaps)
            gaps+=n-j
        if key and last==0:continue
        yield tuple(key),m
@cache
def gam(blocks,q):
    if not blocks:return (1,),(1,)
    r=sum(blocks); acc=[[0]*((r-e)//2+1) for e in range(2)]
    for key,m in lower(blocks,q):
        g=gam(key,q)[0];d=r-sum(key)
        if d%2==0:m=-m
        for e,a in enumerate(acc):
            for i,b in enumerate(path(d-e)):
                t=m*b
                for j,u in enumerate(g):a[i+j]+=t*u
    return tuple(map(tuple,acc))
x=sp.Symbol("x")
def signat(p,t):
    n,d=t.as_integer_ratio()
    a=p[-1]; h=1
    for v in reversed(p[:-1]):
        h*=d;a=a*n+v*h
    return (a>0)-(a<0)
def certify(p):
    z=np.roots([c/p[0] for c in p[::-1]])
    if all(abs(t.imag)<1e-12 and t.real<0 for t in z):
        z=sorted(float(t.real) for t in z)
        cuts=[(z[i]+z[i+1])/2 for i in range(len(z)-1)]
        signs=[(-1)**len(z)]+[signat(p,t) for t in cuts]+[1]
        if all(a*b==-1 for a,b in zip(signs,signs[1:])):return True
    h=sp.Poly.from_list(list(reversed(p)),gens=x)
    return sum((s.count_roots(-sp.oo,0))*m for s,m in h.sqf_list()[1])==h.degree()
start=time.monotonic();n=0
for r in range(5,35):
    for L in range(1,5 if r<=16 else 4):
        from itertools import combinations
        for cuts in combinations(range(1,r),L-1):
            b=tuple(j-i for i,j in zip((0,)+cuts,cuts+(r,)))
            if r>20 and any(c%2 for c in cuts):continue
            for q in (2,4,32):
                p=gam(b,q)[1];n+=1
                if not certify(p):
                    print("FOUND",r,b,q,p,flush=True)
                    raise SystemExit
            if time.monotonic()-start>210:break
        if time.monotonic()-start>210:break
    print("rank",r,"checked total",n,"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>210:break
```
