```python
from math import comb
from fractions import Fraction
from functools import lru_cache as C
import numpy as np
@C(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@C(None)
def B(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def both(r,vals):
    if not r:return (1,),(1,)
    f=[0]*(r//2+1);h=[0]*((r+1)//2)
    for k,c,g in vals:
        if not c:continue
        d=r-k;w=(-1)**(d+1)*c
        for i,v in enumerate(g):
            V=v*w
            for j,u in enumerate(B(d)): f[i+j]+=V*u
            for j,u in enumerate(B(d-1)): h[i+j]+=V*u
    return tuple(f),tuple(h)
@C(None)
def boolF(n):
    return both(n,((j,comb(n,j),boolF(j)) for j in range(n)))[0]
@C(None)
def pts(n,q):return (q**n-1)//(q-1)
@C(None)
def spans(h,j,q):
    if j<h or pts(h,q)<j:return 0
    return comb(pts(h,q),j)-sum(ga(h,i,q)*spans(i,j,q) for i in range(h))
@C(None)
def geom(n,q,e,r):
    def vals():
        for h in range(n+1):
            c=ga(n,h,q)
            for j in range(h,min(r,h+e)):
                yield j,c*spans(h,j,q),boolF(j)
            if h+e<r and pts(h,q)>=h+e:
                yield h+e,c,geom(h,q,e,h+e)[0]
    return both(r,vals())
def margin(h):
    if len(h)==3:return float(1-Fraction(4*h[0]*h[2],h[1]**2))
    t=(h[0]/h[-1])**(1/(len(h)-1))
    roots=np.roots([float(Fraction(v,h[0]))*t**i for i,v in reversed(list(enumerate(h)))])
    if max(abs(roots.imag))>1.e-6:return -1
    a=sorted(abs(roots))
    return min((v-u)/(v+u) for u,v in zip(a,a[1:]))
best=(2,None)
for r in (5,6,7,8,9,10,12,14,16,18):
 for n in range(2,r+4):
  for q in (2,3,7,31,127):
   for e in range(max(0,r-n),min(r-1,max(0,r-n)+4)+1):
    if pts(n,q)<r:continue
    h=geom(n,q,e,r)[1]
    v=margin(h)
    if v<best[0]:best=v,(n,q,e,r)
    if v<0:
        print("candidate",n,q,e,r,h);raise SystemExit
 print(r,best,flush=True)
```
