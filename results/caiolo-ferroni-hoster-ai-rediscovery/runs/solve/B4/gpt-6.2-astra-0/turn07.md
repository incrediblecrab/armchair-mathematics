```python
from math import comb,prod,log,exp
from functools import cache
from itertools import product
import numpy as np
@cache
def N(n,k,q):
 if q==1:return comb(n,k)
 k=min(k,n-k)
 return prod(q**i-1 for i in range(n-k+1,n+1))//prod(q**i-1 for i in range(1,k+1))
def calc(r,groups,aug):
 o=[0]*(r+aug)
 for d,n,f in groups:
  v=n*(-1)**(d+1); run=0
  for i in range(len(o)):
   if i<len(f):run+=f[i]
   if 0<=i-d-aug<len(f):run-=f[i-d-aug]
   o[i]+=v*run
 return tuple(o)
@cache
def F(d,q0,w):
 r=d+sum(a for a,q in w)
 return calc(r,groups(d,q0,w,r),1) if r else (1,)
def groups(d,q0,w,r):
 for s in range(d+1):
  for ij in product(*[range(min(a,r-1)+1) for a,q in w]):
   k=s+sum(ij)
   if k>=r:continue
   n=N(d,s,q0)*prod(N(a,i,q)*q**((d-s)*i) for i,(a,q) in zip(ij,w))
   yield r-k,n,F(s,q0,tuple(sorted((i,q) for i,(a,q) in zip(ij,w) if i)))
def check(h):
 d=len(h)-1;g=[]
 assert h==h[::-1]
 for i in range(d//2+1):g.append(h[i]-sum(g[j]*comb(d-2*j,i-j) for j in range(i)))
 t=(log(g[0])-log(g[-1]))/(len(g)-1)
 w=np.sort_complex(np.roots([exp(log(x)-log(g[0])+i*t) for i,x in reversed(list(enumerate(g)))]))
 if any(abs(x.imag/x)>1e-5 for x in w):return -1
 return min(abs(x/y-1) for x,y in zip(w,w[1:])).real
import random,time
random.seed(17);end=time.monotonic()+70
best={};i=0
while time.monotonic()<end:
 q0=random.choice([2,23,1009]);d=random.choice([1,1,1,2,3])
 l=random.choice([2,2,3,4]);w=tuple(sorted((random.randrange(1,7),q0 if d!=1 else random.choice([2,3,13,101,1009,100003])) for _ in range(l)))
 if d+sum(a for a,q in w)<5:continue
 r=random.randint(5,min(17,d+sum(a for a,q in w)))
 h=calc(r,groups(d,q0,w,r),0)
 z=check(h)
 if z<0:print("FOUND",r,d,q0,w,h,flush=True);break
 if r not in best or z<best[r][0]:best[r]=(round(z,6),d,q0,w)
 i+=1
print(i,sorted(best.items()))
```
