```python
from math import comb
from fractions import Fraction as F
from functools import cache
import numpy as np, time
start=time.monotonic()
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def path(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
@cache
def unif(r,n,q,e):
    if not r:return (1,)
    p=[0]*((r-e)//2+1)
    for j in range(r):
        g=unif(j,j,q,0); m=(-1)**(r-j-1)*G(n,j,q)
        for i,b in enumerate(path(r-j-e)):
            for h,v in enumerate(g):p[i+h]+=m*b*v
    return tuple(p)
def profile(r,n,h,q):
    x=unif(r,n,q,1);y=unif(r-1,r-1,q,0);z=unif(r-1,h,q,0)
    A=G(h,r-1,q); B=G(n,r-1,q)
    return [A*(a-B*b)+B*c for a,b,c in zip(x,y,z)]
count=0;least=(1e90,None)
for r in range(5,34):
    for n in (r+1,r+4,2*r,3*r):
        for q in (2,4,16,128):
            gs=[profile(r,n,h,q) for h in sorted(set([r-1,r,min(r+2,n-1),n-1,(n+r-1)//2]))]
            roots=[]
            for g in gs:
                z=np.roots([c/g[0] for c in g[::-1]])
                if max(abs(z.imag))>1.e-6*max(1.,max(abs(z))):
                    print("inspect",r,n,q,"nonreal pure profile",flush=True);raise SystemExit
                roots.append(np.sort(-z.real))
            cross=min(np.min(roots,axis=0)[1:]/np.max(roots,axis=0)[:-1])
            if cross<least[0]:least=(cross,(r,n,q))
            if cross<0.99999:
                print("possible incompatible profiles",r,n,q,cross,flush=True)
                raise SystemExit
            count+=len(gs)
    if r%4==0:print("rank",r,"checked",count,"relative root gap",least,flush=True)
    if time.monotonic()-start>160:break
```

