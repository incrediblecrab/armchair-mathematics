```python
from math import comb
from fractions import Fraction as Q
from functools import lru_cache as C
import numpy as np
@C(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@C(None)
def B(d):return tuple((-1)**j*comb(d-j,j) for j in range(1+d//2))
def both(r,vals):
    if not r:return (1,),(1,)
    f=[0]*(r//2+1);h=[0]*((r+1)//2)
    for k,c,g in vals:
        d=r-k;w=(-1)**(d+1)*c
        for i,v in enumerate(g):
            V=v*w
            for j,u in enumerate(B(d)): f[i+j]+=V*u
            for j,u in enumerate(B(d-1)): h[i+j]+=V*u
    return tuple(f),tuple(h)
@C(None)
def cone(f,m,n,q,s,r):
    def vals():
        for i in range(min(r,f+1)):
            for j in range(min(r-i,m+1)):
                v=ga(f,i,q)*q**((f-i)*j)
                if j<m:v*=ga(n,j,s)
                yield i+j,v,cone(i,j,j if j<m else n,q,s,i+j)[0]
    return both(r,vals())
def margin(g):
    if len(g)==3:return float(1-Q(4*g[0]*g[2],g[1]**2))
    t=(g[0]/g[-1])**(1/(len(g)-1))
    v=np.roots([float(Q(z,g[0]))*t**i for i,z in reversed(list(enumerate(g)))])
    if max(abs(v.imag))>1.e-6:return -1
    v=sorted(abs(v));return min((b-a)/(a+b) for a,b in zip(v,v[1:]))
best=(2,None)
for r in (5,6,7,9,12,16,19,21):
 for m in sorted({2,3,4,r//2,r-2,r-1,r}):
  for f in sorted({max(1,r-m),r-m+2,r}):
   for s,q in ((1,2),(1,17),(1,257),(2,2),(2,16),(2,256),(4,16),(4,256),(64,4096),(7,49)):
    for n in ((m,m+1,m+4,2*m+12,max(m,q)) if s==1 else (m,m+1,m+3)):
     args=(f,m,n,q,s,r)
     g=cone(*args)[1]
     w=margin(g)
     if w<best[0]:best=w,args
     if w<0:print("candidate",args,g,flush=True);raise SystemExit
 print(r,best,flush=True)
```
