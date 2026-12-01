```python
from math import comb,prod
from functools import lru_cache as memo
import numpy as np
@memo(None)
def G(n,k,q):
    if not 0<=k<=n:return 0
    if k==0 or k==n:return 1
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))
@memo(None)
def freecore(b,w,j,q,Q):
    # j-spaces in F_Q^b containing none of the rational points of a fixed F_q^w
    return sum((-1)**k*q**(k*(k-1)//2)*G(w,k,q)*G(b-k,j-k,Q) for k in range(min(w,j)+1))
@memo(None)
def FH(a,b,w,q,Q,r):
    # Two geometries PG(a-1,q) and PG(b-1,Q) with rational overlap of dimension w.
    if not r:return ((1,),(1,))
    f=[0]*(r+1);h=[0]*r
    for v in range(min(w,r-1)+1):
     for i in range(v,min(a-w+v,r-1)+1):
      A=G(w,v,q)*G(a-w,i-v,q)*q**((w-v)*(i-v))
      for j in range(v,min(b,r-1-i+v)+1):
       d=r-i-j+v
       c=A*freecore(b-v,w-v,j-v,q,Q)
       if not c:continue
       assert c>0
       u=FH(i,j,v,q,Q,r-d)[0];m=c*(-1)**(d+1)
       for k,x in enumerate(u):
        z=x*m;f[k]+=z;h[k]+=z
        if k+d+1<=r:f[k+d+1]-=z
        if k+d<r:h[k+d]-=z
    for k in range(1,r+1):f[k]+=f[k-1]
    for k in range(1,r):h[k]+=h[k-1]
    return tuple(f),tuple(h)
def gamma(h):
 d=len(h)-1;g=[]
 for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
 return g
best=(1e10,None);ns=0
for n in range(5,15):
 for w in range(n):
  for a in range(max(1,w),n+1):
   b=n-a+w
   if not b or b==n:continue
   for q,Q in ((2,4),(2,256),(11,121),(127,127**4)):
    for r in sorted(set([n,max(5,n-3)])):
     h=FH(a,b,w,q,Q,r)[1];g=gamma(h);ns+=1
     roots=np.roots([b/max(g) for b in reversed(g)])
     if max(abs(roots.imag))>1.e-6:
        print("candidate",r,a,b,w,q,Q,g,roots);raise SystemExit
     roots=sorted(abs(i.real) for i in roots);v=min(b/a for a,b in zip(roots,roots[1:]))
     if v<best[0]:best=v,(r,a,b,w,q,Q)
print("glued subfield geometry tuples",ns,"closest ratio",best)
```
