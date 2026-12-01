```python
from math import comb,prod
from functools import cache
import numpy as np
@cache
def c1(n,k):
 if n==0:return int(k==0)
 if not 0<k<=n:return 0
 return c1(n-1,k-1)+(n-1)*c1(n-1,k)
def gaussian(n,k,q):
 return prod(q**i-1 for i in range(n-k+1,n+1))//prod(q**i-1 for i in range(1,k+1))
def upper(r,groups):
 B=[[1]]
 for k in range(1,r+1):
  out=[0]*k
  for j,m in groups(k):
   for i,b in enumerate(B[j]):
    for t in range(i+1,i+k-j):out[t]+=m*b
  B.append(out)
 out=B[-1].copy()
 for j,m in groups(r):
  for i,b in enumerate(B[j]):out[i]+=m*b
 return out
def gamma(h):
 d=len(h)-1
 assert h==h[::-1]
 g=[]
 for i in range(d//2+1):g.append(h[i]-sum(g[j]*comb(d-2*j,i-j) for j in range(i)))
 return g
def stats(h):
 g=gamma(h)
 scale=(g[0]/g[-1])**(1/(len(g)-1))
 w=np.roots([float(v/g[0])*scale**i for i,v in reversed(list(enumerate(g)))])
 return round(max(abs(z.imag)/abs(z) for z in w),6),[round(g[i]**2/(g[i-1]*g[i+1]),2) for i in range(1,len(g)-1)][:8]
for r in (5,8,12,16,24):
 for name,groups in [('partition',lambda k:[(j,c1(k+1,j+1)) for j in range(k)]),('PG2',lambda k:[(j,gaussian(k,j,2)*2**comb(k-j,2)) for j in range(k)]),('PG7',lambda k:[(j,gaussian(k,j,7)*7**comb(k-j,2)) for j in range(k)])]:
  print(r,name,stats(upper(r,groups)))
```
