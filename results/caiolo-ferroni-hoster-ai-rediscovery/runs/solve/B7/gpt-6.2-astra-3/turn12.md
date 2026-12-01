```python
from math import comb,prod,log,exp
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
 A=Q(k,r-1,q);B=Q(n,r-1,q)
 h=geom(n,q,r)[1]
 o=geom(r-1,q,r-1)[0];p=geom(k,q,r-1)[0]
 return [v*den+num*(u-A*t) for v,u,t in zip(h,p,o)]
def cert(g):
 # exact sign checks at negative geometric means of consecutive coefficient ratios;
 # if needed, exact rational Sturm count.
 from math import isqrt,gcd
 D=len(g)-1; ok=True
 for i in range(1,D):
    a,b=g[i-1],g[i+1]
    L=1 << max(10,10+(b.bit_length()-a.bit_length()+1)//2)
    u=isqrt((a*L*L)//b)
    if sum(t*(-u)**j*L**(D-j) for j,t in enumerate(g))*(-1)**i<=0:ok=False;break
 if ok:return D
 import sympy as sp
 G=gcd(*g);P=sp.Poly.from_list([t//G for t in reversed(g)],sp.Symbol('x'))
 return sum(e*p.count_roots(-sp.oo,0) for p,e in P.sqf_list()[1])
params=(27,127,9,25);n,q,r,k=params
g=gamma(ray(*params,Q(n,r-1,q),Q(k,r-1,q)))
print("formal candidate negative real roots, degree",cert(g),len(g)-1,flush=True)
cases=0
for r in range(5,16):
 for k in (r,r+1,2*r,3*r):
  for l in (k,k+2,2*k):
   n=k+l
   for q in (2,7,127):
    for den in (1,2):
     h=ray(n,q,r,k,q**(l*(r-1)),den);g=gamma(h);cases+=1
     if cert(g)!=len(g)-1:
        print("MRD failure",n,q,r,k,den);raise SystemExit
print("exactly real-rooted lifted-MRD tuples",cases)
```

