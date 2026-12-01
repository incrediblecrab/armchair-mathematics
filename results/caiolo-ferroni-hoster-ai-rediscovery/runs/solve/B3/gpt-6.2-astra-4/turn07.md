```python
from math import comb
from fractions import Fraction
from functools import lru_cache as C
import numpy as np

@C(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

@C(None)
def D(k,u,i,v,s,q):
    return ga(u,v,s)*sum((-1)**d*s**comb(d,2)*ga(u-v,d,s)*ga(k-v-d,i-v-d,q)
                          for d in range(min(u-v,i-v)+1))

@C(None)
def B(d):
    return tuple((-1)**j*comb(d-j,j) for j in range(1+d//2))

@C(None)
def geom(k,u,h,s,q,r):
    # Union of PG(k-1,q) and PG(u+h-1,s) sharing PG(u-1,s);
    # the latter PG sits on u shared coordinate axes and h independent axes.
    if r==0:return (1,),(1,)
    f=[0]*(r//2+1);p=[0]*((r+1)//2)
    for i in range(min(k+1,r)):
        for v in range(min(i,u)+1):
            c=D(k,u,i,v,s,q)
            if not c:continue
            assert c>0
            for j in range(min(h+1,r-i)):
                d=r-i-j
                w=(-1)**(d+1)*c*ga(h,j,s)*s**((u-v)*j)
                g=geom(i,v if j else 0,j,s,q,i+j)[0]
                for a,z in enumerate(g):
                    wz=w*z
                    for b,y in enumerate(B(d)):f[a+b]+=wz*y
                    for b,y in enumerate(B(d-1)):p[a+b]+=wz*y
    return tuple(f),tuple(p)

def margin(g):
    if len(g)==3:return float(1-Fraction(4*g[0]*g[2],g[1]**2))
    t=(g[0]/g[-1])**(1/(len(g)-1))
    v=np.roots([float(Fraction(z,g[0]))*t**i for i,z in reversed(list(enumerate(g)))])
    if max(abs(v.imag))>1.e-6:return -1
    v=sorted(abs(v));return min((b-a)/(a+b) for a,b in zip(v,v[1:]))

best=(2,None)
for n in (6,8,10,12,15,18):
    for k in sorted({2,3,n//2,n-2,n-1}):
        h=n-k
        for u in sorted({0,1,k//2,k-1,k}):
            for r in sorted({5,6,max(5,n//2),n-1,n}):
                for s,e in ((2,2),(2,6),(3,3),(7,2),(7,5),(29,2),(29,4)):
                    args=(k,u,h,s,s**e,r)
                    g=geom(*args)[1]
                    w=margin(g)
                    if w<best[0]:best=w,args
                    if w<0:print("candidate",args,g,flush=True);raise SystemExit
    print(n,best,flush=True)
```
