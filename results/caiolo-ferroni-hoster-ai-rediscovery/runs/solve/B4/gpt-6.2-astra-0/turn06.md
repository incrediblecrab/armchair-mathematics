```python
from math import comb,prod,log,exp
from functools import cache
import numpy as np
@cache
def N(n,k,q):
 if k<0 or k>n:return 0
 if q==1:return comb(n,k)
 k=min(k,n-k)
 return prod(q**i-1 for i in range(n-k+1,n+1))//prod(q**i-1 for i in range(1,k+1))
def evalF(r,groups):
 out=[0]*(r+1)
 for d,n,f in groups:
  v=n*(-1)**(d+1)
  for i,b in enumerate(f):
   for j in range(d+1):out[i+j]+=v*b
 return tuple(out)
def evalH(r,groups):
 out=[0]*r
 for d,n,f in groups:
  v=n*(-1)**(d+1)
  for i,b in enumerate(f):
   for j in range(d):out[i+j]+=v*b
 return tuple(out)
def check(h):
 d=len(h)-1;g=[]
 assert h==h[::-1]
 for i in range(d//2+1):g.append(h[i]-sum(g[j]*comb(d-2*j,i-j) for j in range(i)))
 t=(log(g[0])-log(g[-1]))/(len(g)-1)
 w=np.sort_complex(np.roots([exp(log(x)-log(g[0])+i*t) for i,x in reversed(list(enumerate(g)))]))
 if any(abs(x.imag/x)>1e-6 for x in w):return -1
 return min(abs(x/y-1) for x,y in zip(w,w[1:])).real

# k equal pages, each with a single dimension outside a common full projective core
@cache
def groups(d,k,q):
 r=d+k
 return [(r-s-j,N(d,s,q)*comb(k,j)*q**((d-s)*j),F(s,j,q))
         for s in range(d+1) for j in range(k+1) if r>s+j]
@cache
def F(d,k,q):
 return evalF(d+k,groups(d,k,q)) if d+k else (1,)
best=(1e10,None)
for r in range(5,25):
 for d in range(1,r):
  for q in (2,3,7,23,101,1009):
   h=evalH(r,groups(d,r-d,q));v=check(h)
   if v<best[0]:best=v,(r,d,q)
   if v<0:print('FOUND',r,d,q,h,flush=True);raise SystemExit
 print(r,best,flush=True)
```
