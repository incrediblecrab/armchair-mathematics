```python
from math import comb,prod
from functools import lru_cache as memo
from itertools import product
import numpy as np
@memo(None)
def ga(n,k,q):
 if k<0 or k>n:return 0
 if q==1:return comb(n,k)
 return prod(q**(n-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))
# Boolean or projective ambient spaces, restricted to total rank < r + a single top.
@memo(None)
def Hprod(d,q,e,p):
 if d+e==0:return (1,)
 h=[q**comb(d,2)*p**comb(e,2)]+[0]*(d+e-1)
 for i in range(d+1):
  for j in range(e+1):
   s=d+e-i-j
   if s<2:continue
   n=ga(d,i,q)*ga(e,j,p)*q**comb(d-i,2)*p**comb(e-j,2)
   for k,v in enumerate(Hprod(i,q,j,p)):
    for l in range(1,s):h[k+l]+=n*v
 return tuple(h)
@memo(None)
def W(d,q,e,p,s):
 # reduced characteristic coefficient of product; (-1)^(s+1) truncated Mobius at rank s+1
 if s==0:return 1
 v=0
 for i in range(max(0,s-e),min(d,s)+1):
  j=s-i;v+=ga(d,i,q)*ga(e,j,p)*q**comb(i,2)*p**comb(j,2)
 return v-W(d,q,e,p,s-1)
def hg(d,q,e,p,r):
 h=[W(d,q,e,p,r-1)]+[0]*(r-1)
 for i in range(min(r-2,d)+1):
  for j in range(min(r-2-i,e)+1):
   s=r-i-j
   n=ga(d,i,q)*ga(e,j,p)*W(d-i,q,e-j,p,s-1)
   for k,v in enumerate(Hprod(i,q,j,p)):
    for l in range(1,s):h[k+l]+=n*v
 g=[]
 for i in range((r-1)//2+1):
  v=h[i];g.append(v)
  for j in range(r-2*i):h[i+j]-=v*comb(r-1-2*i,j)
 assert not any(h)
 return g
def test(g):
 # geometrically scale variable for numerical conditioning
 s=(g[0]/g[-1])**(1/(len(g)-1))
 z=np.roots([c/g[0]*s**i for i,c in reversed(list(enumerate(g)))])
 if any(abs(x.imag)>abs(x.real)*1e-5 for x in z):return -1
 z=sorted(z.real);return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=[]
for r in [5,6,7,9,12]:
 for q in (2,11,101):
  for d in (r//2,r,r+2):
   for p in (1,2,q):
    for e in (1,2,r-2,r,r+2) if p!=1 else sorted({1,3,r,2*r,q//2+1,q,3*q,q*q,3*q*q,q**4}):
     if d+e<r:continue
     g=hg(d,q,e,p,r);z=test(g);best.append((z,r,d,q,e,p))
     if z<0:
      print("candidate",best[-1],g);raise SystemExit
 print(r, sorted(t for t in best if t[1]==r)[:3],flush=True)
```

