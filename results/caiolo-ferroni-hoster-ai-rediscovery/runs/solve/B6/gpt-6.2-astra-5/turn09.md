```python
from math import comb,log,exp,prod
from functools import lru_cache
import numpy as np
@lru_cache(None)
def u(n):return [(-1)**j*comb(n-j,j) for j in range(n//2+1)]
def elg(s,m,k,r):
    # rank-r truncation of k-th elongation after m-fold parallel thickening
    z=len(s)-1;N=[[(prod(s[j]-s[a] for a in range(i))//prod(s[i]-s[a] for a in range(i))) for i in range(j+1)] for j in range(z+1)]
    span=[];A=[]
    for j in range(r):
        A.append((j,{a:comb(j,a) for a in range(j+1)}))
    ix={}
    for h in range(z+1):
        p=[comb(m*s[h],j)-sum(N[h][i]*span[i][j] for i in range(h)) for j in range(r)]
        span.append(p)
        if m*s[h]-h<k or (h+k>=r and h<z):continue
        d={}
        for j in range(min(h+k,r)):
            d[j]=sum(N[h][i]*span[i][j] for i in range(max(j-k+1,0),h+1))
        d.update({ix[i]:N[h][i] for i in ix})
        ix[h]=len(A)
        A.append((min(h+k,r),d))
    return A
def gamma(A):
    G=[]
    for i,(k,d) in enumerate(A):
        if i==0:G.append([1]);continue
        last=i==len(A)-1;g=[0]*((k-last)//2+1)
        for j,v in d.items():
            if j==i:continue
            t=k-A[j][0];v*=1 if t%2 else -1
            for b,w in enumerate(u(t-last)):
                p=v*w
                for a,c in enumerate(G[j]):g[a+b]+=p*c
        G.append(g)
    return G[-1]
def margin(g):
    h=(log(g[0])-log(g[-1]))/(len(g)-1)
    a=[log(c)+i*h for i,c in enumerate(g)]
    z=np.roots([exp(v-max(a)) for v in reversed(a)])
    if any(abs(v.imag)>1e-6*abs(v) for v in z):return -max(abs(v.imag)/abs(v) for v in z)
    b=sorted(abs(v) for v in z)
    return min((v-w)/(v+w) for w,v in zip(b,b[1:]))
best=(1,None)
for r in [5,6,7,9,11,15,19]:
 for k in sorted({1,2,3,r//2,r-2}):
  for h in sorted({r-k,r,r+3}):
   for q in [1,2,7,97]:
    for m in [1,2,10,10000]:
     s=[(q**i-1)//(q-1) if q>1 else i for i in range(h+1)]
     if m*s[-1]-h<=k:continue
     g=gamma(elg(s,m,k,r)); b=margin(g)
     if b<best[0]:best=b,(r,k,h,q,m)
     if b<0:print('candidate',best,g);raise SystemExit
print(best)
```
