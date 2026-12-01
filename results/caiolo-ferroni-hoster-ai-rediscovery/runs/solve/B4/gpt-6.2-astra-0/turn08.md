```python
from math import comb,prod,log,exp
from functools import cache
import numpy as np,time
@cache
def N(n,k,q):
 if k<0 or k>n:return 0
 if k==0 or k==n:return 1
 return N(n-1,k-1,q)+q**k*N(n-1,k,q)
def pts(s,q):return (q**s-1)//(q-1)
@cache
def spanning(s,m,q):
 if m<s or m>pts(s,q):return 0
 if m==s==0:return 1
 return comb(pts(s,q),m)-sum(N(s,i,q)*spanning(i,m,q) for i in range(s))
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
def B(r):
 return calc(r,((r-i,comb(r,i),B(i)) for i in range(r)),1) if r else (1,)
def groups(s,q,k,r):
 for t in range(s+1):
  n=N(s,t,q)
  for m in range(t,min(r,t+k,pts(t,q)+1)):
   v=spanning(t,m,q)
   if v:yield r-m,n*v,B(m)
  if pts(t,q)>=t+k and t+k<r:
   yield r-t-k,n,F(t,q,k)
@cache
def F(s,q,k):
 r=min(pts(s,q),s+k)
 return calc(r,groups(s,q,k,r),1) if r else (1,)
def check(h):
 d=len(h)-1;g=[]
 assert h==h[::-1]
 for i in range(d//2+1):g.append(h[i]-sum(g[j]*comb(d-2*j,i-j) for j in range(i)))
 t=(log(g[0])-log(g[-1]))/(len(g)-1)
 w=np.sort_complex(np.roots([exp(log(x)-log(g[0])+i*t) for i,x in reversed(list(enumerate(g)))]))
 if any(abs(x.imag/x)>1e-5 for x in w):return -1
 return min(abs(x/y-1) for x,y in zip(w,w[1:])).real
best={};n=0;end=time.monotonic()+70
for s in range(2,17):
 for q in (2,3,7,23,101,1009):
  for k in range(min(pts(s,q)-s,18)+1):
   for r in range(max(5,s+k-5),s+k+1):
    h=calc(r,groups(s,q,k,r),0)
    z=check(h);n+=1
    if z<0:
     print('CANDIDATE',s,q,k,r,h,flush=True);raise SystemExit
    if r not in best or z<best[r][0]:best[r]=(round(z,5),s,q,k)
 if time.monotonic()>end:break
print(n,best)
```
