```python
from math import comb,prod
from functools import lru_cache as memo
from itertools import product
import numpy as np
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))
def fh(lo,r):
    a=[0]*(r+1);b=[0]*r
    for j,c,f in lo:
        d=r-j;s=c*(-1)**(d+1)
        for k,t in enumerate(f):
            v=s*t;a[k]+=v
            if k+d+1<=r:a[k+d+1]-=v
            b[k]+=v
            if k+d<r:b[k+d]-=v
    for k in range(1,r+1):a[k]+=a[k-1]
    for k in range(1,r):b[k]+=b[k-1]
    return a,b
@memo(None)
def FH(w,I,q,r):
    if not r:return ([1],[1])
    # PG pages with common spine of vector dimension w, extra dimensions I.
    lo=[]
    for a in range(min(w,r-1)+1):
        for p in product(*(range(min(i,r-a-1)+1) for i in I)):
            j=a+sum(p)
            if j>=r:continue
            u=tuple(sorted(i for i in p if i))
            c=Q(w,a,q)*prod(Q(k,i,q) for k,i in zip(I,p))*q**((w-a)*sum(p))
            lo.append((j,c,FH(a,u,q,j)[0]))
    return fh(lo,r)
def gamma(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return g
def partitions(n,low=1):
    if n==0:yield ()
    for i in range(low,n+1):
        for p in partitions(n-i,i):yield (i,)+p
best=(1e10,None);ns=0
for n in range(5,14):
 for w in range(1,n-1):
  for I in partitions(n-w):
   if len(I)>4 or len(I)<2:continue
   for q in (2,7,127):
    for r in sorted(set([n,max(5,n-2)])):
     h=FH(w,I,q,r)[1];g=gamma(h);ns+=1
     roots=np.roots([i/max(g) for i in reversed(g)])
     if max(abs(roots.imag))>1.e-6:
        print("candidate",r,w,I,q,g,roots);raise SystemExit
     roots=sorted(abs(i.real) for i in roots);v=min(b/a for a,b in zip(roots,roots[1:]))
     if v<best[0]:best=v,(r,w,I,q)
print("parameter tuples",ns,"closest ratio",best)
```
