```python
from math import comb,prod
from functools import lru_cache as memo
from itertools import product
from fractions import Fraction as Q
import numpy as np
@memo(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@memo(None)
def B(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def accum(p,b,c,g):
    for i,bi in enumerate(b):
        for j,gj in enumerate(g):
            p[i+j]+=bi*c*gj
def both(r,vals):
    if not r:return (1,),(1,)
    f=[0]*(r//2+1);h=[0]*((r+1)//2)
    for k,c,g in vals:
        d=r-k;w=(-1)**(d+1)*c
        accum(f,B(d),w,g);accum(h,B(d-1),w,g)
    return tuple(f),tuple(h)
@memo(None)
def aug(i,j,q,s):
    return both(i+j,((k+l,ga(i,k,q)*ga(j,l,s),aug(k,l,q,s)) for k in range(i+1) for l in range(j+1) if k+l<i+j))[0]
def cloud(r,n,m,q,s):
    return both(r,((k+l,ga(n,k,q)*ga(m,l,s),aug(k,l,q,s)) for k in range(min(r,n+1)) for l in range(min(r-k,m+1))))[1]
def margin(h):
    if len(h)==3:return float(1-Q(4*h[0]*h[2],h[1]**2))
    t=(h[0]/h[-1])**(1/(len(h)-1))
    roots=np.roots([float(Q(v,h[0]))*t**i for i,v in reversed(list(enumerate(h)))])
    if max(abs(roots.imag))>1.e-6:return -1
    a=sorted(abs(roots))
    return min((v-u)/(v+u) for u,v in zip(a,a[1:]))
best=(2,None)
for r in (5,6,7,9,11,14,17,20):
 for n in (r//2,r-2,r,r+2):
  for q in (2,7,31):
   for j in sorted(set([0,1,2,n//2,n-2,n-1])):
    for mult in (1,4,16):
     m=max(r,mult*q**j)
     h=cloud(r,n,m,q,1)
     v=margin(h)
     if v<best[0]:best=v,(r,n,q,m)
     if v<0:
        print("candidate",r,n,q,m,h,flush=True);raise SystemExit
 print(r,best,flush=True)
```

