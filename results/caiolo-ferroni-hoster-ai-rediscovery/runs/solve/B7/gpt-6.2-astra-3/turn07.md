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
def upper(r,lo):
    # H*=A^{-1}B; A_d=(-1)^d[d+1]_x, B_d=(-x)^d.
    b=[0]*(r+1);b[-1]=(-1)**r
    for d,c,h in lo:
        w=(-1)**(d+1)*c
        for k,t in enumerate(h):
            b[k]+=w*t
            if k+d+1<=r:b[k+d+1]-=w*t
    # Difference array above for products; B only at last position.
    for k in range(1,r+1):b[k]+=b[k-1]
    assert b[-1]==0
    return tuple(b[:-1])
@memo(None)
def PG(r,q):
    if r==0:return (1,)
    return upper(r,[(d,Q(r,d,q),PG(r-d,q)) for d in range(1,r+1)])
@memo(None)
def aff(r,s,p,q):
    # Full AG(r-1,q) plus PG(s-1,p) at infinity.
    # p=1 means s independent directions (Boolean restriction).
    if r==0:return (1,)
    lo=[(d,Q(s,d,p),aff(r-d,s-d,p,q)) for d in range(1,s+1)]
    for d in range(1,r+1):
        lo.append((d,q**(r-d)*Q(r-1,d-1,q),PG(r-d,q)))
    return upper(r,lo)
def gamma(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return g
print("PG and affine plane",PG(3,3),aff(3,0,1,3))
best=(1e10,None);ns=0
for r in range(5,21):
 for p in (1,2,3,7,31):
  for q in ([2,7,31,257] if p==1 else [p,p**2,p**4]):
   for s in range(r):
    h=aff(r,s,p,q);g=gamma(h);ns+=1
    roots=np.roots([i/max(g) for i in reversed(g)])
    if max(abs(roots.imag))>1.e-6:
        print("candidate",r,s,p,q,g,roots);raise SystemExit
    roots=sorted(abs(i.real) for i in roots);v=min(b/a for a,b in zip(roots,roots[1:]))
    if v<best[0]:best=v,(r,s,p,q)
print("parameter tuples",ns,"closest ratio",best)
```
