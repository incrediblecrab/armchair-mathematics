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
 f=[0]*(r+1);h=[0]*r
 for j,c,p in lo:
  d=r-j;m=c*(-1)**(d+1)
  for k,x in enumerate(p):
   z=x*m;f[k]+=z;h[k]+=z
   if k+d+1<=r:f[k+d+1]-=z
   if k+d<r:h[k+d]-=z
 for k in range(1,r+1):f[k]+=f[k-1]
 for k in range(1,r):h[k]+=h[k-1]
 return f,h
@memo(None)
def geom(n,q,r):
 if not r:return ([1],[1])
 return fh([(j,Q(n,j,q),geom(j,q,j)[0]) for j in range(r)],r)
def gamma(h):
 d=len(h)-1;g=[]
 for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
 return g
def ray(n,q,r,k,num,den):
 # replacement of num/den of all rank-(r-1) spaces by larger hyperplanes
 A=Q(k,r-1,q);B=Q(n,r-1,q)
 h=geom(n,q,r)[1]
 o=geom(r-1,q,r-1)[0];p=geom(k,q,r-1)[0]
 return [v*den*A+num*B*(u-A*t) for v,u,t in zip(h,p,o)]
best=(1e10,None);ns=0
for r in range(5,19):
 for q in (1,2,7,127):
  for n in (r+2,2*r,4*r,8*r,16*r) if q==1 else (r+2,2*r,3*r):
   for k in sorted(set([r,(r+n)//2,n-2,r+1])):
    if k>=n:continue
    for num,den in ((1,1),(1,2),(1,16),(15,16)):
     h=ray(n,q,r,k,num,den);g=gamma(h);ns+=1
     if min(g)<=0:continue
     roots=np.roots([b/max(g) for b in reversed(g)])
     if max(abs(roots.imag))>1.e-6:
      print("formal q-paving candidate",r,n,q,k,num,den,g,roots);raise SystemExit
     roots=sorted(abs(i.real) for i in roots);v=min(b/a for a,b in zip(roots,roots[1:]))
     if v<best[0]:best=v,(r,n,q,k,num,den)
print("q-paving formal parameters",ns,"closest ratio",best)
```
