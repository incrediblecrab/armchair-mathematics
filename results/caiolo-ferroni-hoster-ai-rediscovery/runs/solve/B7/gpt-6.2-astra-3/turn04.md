```python
from math import comb,prod
from functools import lru_cache as cache
from itertools import product
import numpy as np
@cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))
def fh_from(lowers,r):
    a=[0]*(r+1);b=[0]*r
    for j,c,f in lowers:
        gap=r-j;w=c*(-1)**(gap+1)
        for k,t in enumerate(f):
            v=w*t;a[k]+=v
            if k+gap+1<=r:a[k+gap+1]-=v
            if k<r:b[k]+=v
            if k+gap<r:b[k+gap]-=v
    for k in range(1,r+1):a[k]+=a[k-1]
    for k in range(1,r):b[k]+=b[k-1]
    return a,b
@cache(None)
def sum_f(parts):
    r=sum(d for n,q,d in parts)
    if r==0:return (1,)
    return sum_fh(parts,r)[0]
def sum_fh(parts,r):
    lower=[]
    for p in product(*(range(min(d,r-1)+1) for n,q,d in parts)):
        j=sum(p)
        if j>=r:continue
        c=prod(gb(n,i,q) if i<d else 1 for (n,q,d),i in zip(parts,p))
        v=tuple(sorted((n if i==d else i,q,i) for (n,q,d),i in zip(parts,p) if i))
        lower.append((j,c,sum_f(v)))
    return fh_from(lower,r)
def gamma(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return g
print("cross-check",sum_fh(((4,1,4),),3))
best=(1e10,None); tried=0
for r in range(5,12):
 for d in range(2,r+1):
  for q in (2,5,31,257):
   for m in set([max(1,r-d),r,4*r,q,q*q,q**max(1,(d-1)//2)]):
    if d+m<r:continue
    for t in set((min(r,m),min(m,max(1,r-d)),min(m,3))):
     if d+t<r:continue
     parts=((d,q,d),(m,1,t))
     h=sum_fh(parts,r)[1];g=gamma(h);tried+=1
     roots=np.roots([i/max(g) for i in reversed(g)])
     if max(abs(roots.imag),default=0)>1e-5:
      print("Candidate",r,parts,g,roots);raise SystemExit
     roots=sorted(abs(i.real) for i in roots)
     s=min((b/a for a,b in zip(roots,roots[1:])),default=1e10)
     if s<best[0]:best=s,(r,parts,g)
print("families tried",tried,"closest gamma-root ratio",best)
```
