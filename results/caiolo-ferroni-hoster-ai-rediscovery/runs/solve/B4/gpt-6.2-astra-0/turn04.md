```python
from math import comb, prod
from functools import cache
import numpy as np
@cache
def N(n,k,q):
 if k<0 or k>n:return 0
 if q==1:return comb(n,k)
 k=min(k,n-k)
 return prod(q**i-1 for i in range(n-k+1,n+1))//prod(q**i-1 for i in range(1,k+1))
def mob(d,q):return q**comb(d,2)
@cache
def H(a,b,q,p):
 r=a+b
 if not r:return (1,)
 m=mob(a,q)*mob(b,p)
 out=[m]+[0]*(r-1)
 for i in range(a+1):
  for j in range(b+1):
   d=r-i-j
   if d<2:continue
   u=N(a,i,q)*N(b,j,p)*mob(a-i,q)*mob(b-j,p)
   for k,v in enumerate(H(i,j,q,p)):
    for l in range(1,d):out[k+l]+=u*v
 return tuple(out)
def trunc(a,b,q,p,r):
 @cache
 def W(A,B,k):
  return sum(N(A,i,q)*N(B,k-i,p)*mob(i,q)*mob(k-i,p) for i in range(max(0,k-B),min(k,A)+1))
 def mt(i,j,d):
  return sum((-1)**(d-1-k)*W(a-i,b-j,k) for k in range(d))
 out=[mt(0,0,r)]+[0]*(r-1)
 for i in range(min(r-2,a)+1):
  for j in range(min(r-2-i,b)+1):
   d=r-i-j
   u=N(a,i,q)*N(b,j,p)*mt(i,j,d)
   for k,v in enumerate(H(i,j,q,p)):
    for l in range(1,d):out[k+l]+=u*v
 return out
def gamma(h):
 d=len(h)-1;g=[]
 assert h==h[::-1]
 for i in range(d//2+1):g.append(h[i]-sum(g[j]*comb(d-2*j,i-j) for j in range(i)))
 return g
def check(g):
 if len(g)==3:return float(g[1]**2/(4*g[0]*g[2]))
 from math import log,exp
 t=(log(g[0])-log(g[-1]))/(len(g)-1)
 w=np.sort_complex(np.roots([exp(log(x)-log(g[0])+i*t) for i,x in reversed(list(enumerate(g)))]))
 if any(abs(x.imag/x)>1e-5 for x in w):return -1
 return min(abs(x/y-1) for x,y in zip(w,w[1:])).real
for r in (5,6,7,9,12):
 best=(1e100,None)
 for q in (2,7,97,1009):
  for a in range(2,r+1):
   for p in (1,2,q):
    for b in ([max(r-a,1),r, q, q*q, q**3] if p==1 else [max(r-a,1),r//2,r,r+3]):
     if a+b<r:continue
     h=trunc(a,b,q,p,r);g=gamma(h);v=check(g)
     if v<best[0]:best=v,(a,b,q,p,[round(x/g[0],6) for x in g])
     if v<0:print('FOUND',r,a,b,q,p,h,flush=True);raise SystemExit
 print(r,best,flush=True)
```
