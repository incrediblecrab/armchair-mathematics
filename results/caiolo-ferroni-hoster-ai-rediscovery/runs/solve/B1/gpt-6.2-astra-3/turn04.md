```python
from math import comb
from functools import cache
import numpy as np
from itertools import product
def get(q,dmax,nmax):
 @cache
 def G(d,a):
  if not 0<=a<=d:return 0
  if a==0:return 1
  return G(d-1,a-1)+q**a*G(d-1,a)
 @cache
 def mu(d,n,k):
  return sum(q**comb(a,2)*G(d,a)*comb(n,k-a) for a in range(max(0,k-n),min(k,d)+1))
 @cache
 def mut(d,n,k):
  if k==0:return 1
  return mu(d,n,k-1)-mut(d,n,k-1) if k>1 else 1
 @cache
 def H(d,n,r):
  h=[mut(d,n,r)]+[0]*(r-1) if r else [1]
  for a in range(min(r-2,d)+1):
   for b in range(min(r-2-a,n)+1):
    j=a+b
    v=G(d,a)*comb(n,b)*mut(d-a,n-b,r-j)
    for i,c in enumerate(H(a,b,j)):
     for e in range(1,r-j):h[i+e]+=v*c
  return h
 return H
def gt(h):
 d=len(h)-1
 g=[]
 for i in range(d//2+1):
  g.append(h[i]-sum(comb(d-2*j,i-j)*v for j,v in enumerate(g)))
 return g
def check(g):
 if not g[-1]:return True
 import math
 s=math.exp((math.log(g[0])-math.log(g[-1]))/(len(g)-1))
 gg=[math.exp(math.log(v)-math.log(g[0])+i*math.log(s)) for i,v in enumerate(g)]
 z=np.roots(gg[::-1])
 return max(abs(z.imag)/(1e-20+abs(z)))<1e-5
ct=0
for q in (2,7,127,10007):
 H=get(q,30,30)
 for d in (3,6,9,12,16,24):
  for n in (1,3,7,12,30,100,q,q*q,q**4,q**8):
   for r in (7,9,12,16,20,24):
    if r>d+n:continue
    h=H(d,n,r);g=gt(h)
    if not check(g):
     print("candidate",q,d,n,r,g,flush=True)
     raise SystemExit
    ct+=1
print("no candidates",ct)
```
