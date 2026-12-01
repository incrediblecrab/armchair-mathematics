```python
from math import comb, log, exp
from functools import cache
import numpy as np
def book(q,D,K):
 @cache
 def G(d,a):
  if not 0<=a<=d:return 0
  if a==0:return 1
  return G(d-1,a-1)+q**a*G(d-1,a)
 def flats(d,k,a,b):return G(d,a)*comb(k,b)*q**((d-a)*b)
 @cache
 def mu(d,k,r):
  if r<=1:return 1
  if r==d+k:return q**(comb(d,2)+d*k)
  j=r-1
  return sum(flats(d,k,a,j-a)*mu(a,j-a,j) for a in range(max(0,j-k),min(j,d)+1))-mu(d,k,j)
 @cache
 def H(d,k,r):
  if not r:return [1]
  h=[mu(d,k,r)]+[0]*(r-1)
  for a in range(min(r-2,d)+1):
   for b in range(min(r-2-a,k)+1):
    j=a+b;v=flats(d,k,a,b)*mu(d-a,k-b,r-j)
    for i,c in enumerate(H(a,b,j)):
     for e in range(1,r-j):h[i+e]+=v*c
  return h
 return H
def gt(h):
 d=len(h)-1;g=[]
 for i in range(d//2+1):g.append(h[i]-sum(comb(d-2*j,i-j)*v for j,v in enumerate(g)))
 return g
def check(g):
 if len(g)<3:return True
 s=(log(g[0])-log(g[-1]))/(len(g)-1)
 gg=[exp(log(v)-log(g[0])+i*s) for i,v in enumerate(g)]
 z=np.roots(gg[::-1])
 return max(abs(z.imag)/(1e-20+abs(z)))<1e-4
for q in (2,7,97,10007):
 H=book(q,20,20)
 for d in (1,2,3,4,6,9,15):
  for k in (2,3,5,8,12,18,40):
   for r in set((5,7,9,13,16,min(d+k,22))):
    if r>d+k:continue
    g=gt(H(d,k,r))
    if not check(g):
     print("Candidate",q,d,k,r,g,flush=True)
     raise SystemExit
print("no book candidates")
```
