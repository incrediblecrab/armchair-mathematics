```python
from math import comb, log, exp
from functools import lru_cache as C
import numpy as np
@C(None)
def Q(d,j,q):
    if j<0 or j>d:return 0
    if j==0 or j==d:return 1
    return Q(d-1,j-1,q)+q**j*Q(d-1,j,q)
def pts(j,q):return (q**j-1)//(q-1)
@C(None)
def span(j,s,q,b):
    if s<j:return 0
    return comb(b*pts(j,q),s)-sum(Q(j,i,q)*span(i,s,q,b) for i in range(j))
@C(None)
def calc(d,q,b,k,r):
    if r==0:return (1,), (1,)
    A=[0]*(r+1); B=[0]*(r+1)
    def add(i,c,lower):
        e=r-i; z=c*(-1)**e
        for a,b0 in enumerate(lower):
            B[a+e]+=z*b0
            for j in range(e+1):A[a+j]-=z*b0
    if q==1:
        for i in range(r):add(i,comb(d,i),calc(i,1,1,0,i)[0])
    else:
        for i in range(r):
            c=sum(Q(d,j,q)*span(j,i,q,b) for j in range(max(0,i-k+1),min(i,d)+1))
            if c:add(i,c,calc(i,1,1,0,i)[0])
        for j in range(d+1):
            if j+k>=r or b*pts(j,q)-j<k:continue
            add(j+k,Q(d,j,q),calc(j,q,b,k,j+k)[0])
    h=tuple(x+y for x,y in zip(A,B))
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return tuple(A),h[:-1]
def gamma(h):
    a=list(h); d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1): a[i+j]-=g[-1]*comb(d-2*i,j)
    assert not any(a)
    return tuple(g)
def gap(g):
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=np.roots([exp(log(c)-log(g[0])+i*s) for i,c in reversed(list(enumerate(g)))])
    if max(abs(z.imag)/abs(z))>1.e-6:return -1
    z.sort();return min(z[:-1]/z[1:]-1)
best=1e6; total=0
for q in [2,3,7,31,256,65537]:
 for d in range(2,12):
  for b in [1,3,128]:
   for k in range(min(b*pts(d,q)-d,8)+1):
    for r in range(max(5,d+k-4),d+k+1):
     h=calc(d,q,b,k,r)[1];g=gamma(h);v=gap(g);total+=1
     if v<best:best,rec=v,(d,q,b,k,r)
     if v<0:break
    if best<0:break
   if best<0:break
  if best<0:break
 if best<0:break
print("tested",total,"min gap",best,"at",rec,flush=True)
```

