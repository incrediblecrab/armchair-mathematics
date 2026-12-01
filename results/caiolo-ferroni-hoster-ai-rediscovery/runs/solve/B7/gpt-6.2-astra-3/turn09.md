```python
from math import comb,prod
from functools import lru_cache as memo
import numpy as np
@memo(None)
def Q(n,k,q):
    if not 0<=k<=n:return 0
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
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
def Bool(j):
    return fh([(i,comb(j,i),Bool(i)) for i in range(j)],j)[0] if j else (1,)
@memo(None)
def span(j,i,q,t):
    n=t*Q(j,1,q)
    return comb(n,i)-sum(Q(j,z,q)*span(z,i,q,t) for z in range(j))
@memo(None)
def lift(s,q,t,k,r):
    # Uniform elongation by k of parallelized projective geometry, then truncate to r.
    lo=[]
    for j in range(s+1):
        m=t*Q(j,1,q);c=Q(s,j,q)
        for i in range(j,min(r,m+1,j+k)):
            w=span(j,i,q,t)
            if w:lo.append((i,c*w,Bool(i)))
        if m>=j+k and j+k<r:
            lo.append((j+k,c,lift(j,q,t,k,j+k)[0]))
    return fh(lo,r)
def gamma(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return g
best=(1e10,None);ns=0
for s in range(2,13):
 for q in (1,2,7,127):
  for t in (1,3,31,1024):
   for k in range(1,9):
    for r in sorted(set([s+k,max(5,s+k-2)])):
     if r>t*Q(s,1,q) or r>s+k or r<5:continue
     h=lift(s,q,t,k,r)[1];g=gamma(h);ns+=1
     roots=np.roots([b/max(g) for b in reversed(g)])
     if max(abs(roots.imag))>1.e-6:
        print("candidate",r,s,q,t,k,g,roots);raise SystemExit
     roots=sorted(abs(i.real) for i in roots);v=min(b/a for a,b in zip(roots,roots[1:]))
     if v<best[0]:best=v,(r,s,q,t,k)
print("lift tuples",ns,"closest ratio",best)
```
