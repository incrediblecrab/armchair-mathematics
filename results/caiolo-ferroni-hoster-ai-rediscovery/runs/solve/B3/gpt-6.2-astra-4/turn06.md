```python
from math import comb, factorial
from functools import lru_cache as C
from fractions import Fraction as Q
import numpy as np
@C(None)
def B(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
@C(None)
def partitions(a,b,u,k):
    # All k blocks are universal after contraction:
    # each must have a universal vertex, or vertices from both independent sets.
    if min(a,b,u,k)<0:return 0
    if not k:return int(a+b+u==0)
    if a+b+u<k:return 0
    A,Bb,U=a-int(a>0),b-int(a==0 and b>0),u-int(a+b==0)
    return sum(comb(A,i)*comb(Bb,j)*comb(U,l)*partitions(i,j,l,k-1)
               for i in range(A+1) for j in range(Bb+1) for l in range(U+1)
               if l<u or (i<a and j<b))
@C(None)
def terms(a,b,u):
    n=a+b+u; out=[]
    for i in range(a+1):
     for j in range(b+1):
      for l in range(n-i-j+1):
       d=n-i-j-l
       if not d:continue
       core=[0]*(d+1)
       for A in range(a-i+1):
        for D in range(b-j+1):
         for U in range(u+1):
          e=A+D+U-l
          if e>=0:
           core[e]+=comb(a-i,A)*comb(b-j,D)*comb(u,U)*partitions(A,D,U,l)
       m=comb(a,i)*comb(b,j)
       if any(core):out.append((d,i,j,l,tuple(v*m for v in core)))
    return out
@C(None)
def gam(a,b,u,r,q):
    p=[(-1)**(r+1)*v for v in B(r-1)]
    for d,i,j,l,c in terms(a,b,u):
        if d>=r:continue
        w=(-1)**(d+1)*sum(v*q**s for s,v in enumerate(c))
        g=gam(i,j,l,r-d,q)
        for k,v in enumerate(B(d)):
            for h,z in enumerate(g):
                p[k+h]+=w*v*z
    return tuple(p)
def margin(g):
    if len(g)==3:return float(1-Q(4*g[0]*g[2],g[1]**2))
    t=(g[0]/g[-1])**(1/(len(g)-1))
    v=np.roots([float(Q(z,g[0]))*t**i for i,z in reversed(list(enumerate(g)))])
    if max(abs(v.imag))>1.e-6:return -1
    v=sorted(abs(v));return min((b-a)/(a+b) for a,b in zip(v,v[1:]))
best=(2,None)
print('check boolean',gam(0,0,5,5,0),flush=True)
for n in (6,8,10,12,15,19):
 for a,b in [(0,0),(n,0),(n-1,1),(n-2,2),(n//2,n-n//2),(n//2,0),(n//3,n//3)]:
  for q in (1,3,17,257,65536):
   for r in sorted(set([5,6,n,n-1,max(n//2,5)])):
    if r>n:continue
    g=gam(a,b,n-a-b,r,q)
    v=margin(g)
    if v<best[0]:best=v,(a,b,n-a-b,r,q)
    if v<0:print("candidate",best,g);raise SystemExit
 print(n,best,flush=True)
```
