```python
from math import comb, prod
from functools import lru_cache as memo
import numpy as np
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    if not 0<=k<=n:return 0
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
def PF(z,k,q):
    if z+k==0:return [1]
    return fh([(i+j,Q(z,i,q)*comb(k,j),PF(i,j,q)) for i in range(z+1)
               for j in range(k+1) if i+j<z+k],z+k)[0]
def trial(r,s,t,q):
    # PG(r-1,q) plus t independently generic points on one rational s-space.
    F={}
    for b in range(s,r+1):
        lo=[]
        for z in range(b):
            for w in range(max(0,z-b+s),min(s,z)+1):
                c=Q(s,w,q)*Q(b-s,z-w,q)*q**((s-w)*(z-w))
                if w==s:lo.append((z,c,F[z]))
                else:
                    for i in range(min(t,s-w-1)+1):
                        lo.append((z+i,c*comb(t,i),PF(z,i,q)))
        F[b],h=fh(lo,b)
    return h
def gamma(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return g
print("rank-3 check PG(2,2) and 1 free point",trial(3,3,1,2))
best=(1e10,None);ns=0
for r in range(5,13):
 for q in (2,7,67,1021):
  for s in range(2,r+1):
   for t in sorted(set([1,3]+[q**k for k in range(1,r,2)]+[int(q**(k+.5)) for k in range(0,r,2)])):
    h=trial(r,s,t,q);g=gamma(h);ns+=1
    roots=np.roots([i/max(g) for i in reversed(g)])
    if max(abs(roots.imag))>1.e-6:
        print("candidate",r,s,t,q,g,roots);raise SystemExit
    roots=sorted(abs(i.real) for i in roots);v=min(b/a for a,b in zip(roots,roots[1:]))
    if v<best[0]:best=v,(r,s,t,q)
print("parameter tuples",ns,"closest ratio",best)
```
