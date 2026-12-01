```python
from math import comb
from functools import lru_cache as memo
from itertools import combinations
import numpy as np
from random import Random
# Restrictions of PG to a union of layers of a fixed complete flag.
# A flat has a pivot set J with its last pivot in an occupied layer.
# Subspaces with pivot set J are counted by the Schubert cell formula.
@memo(None)
def lower(mask,q):
 n=mask.bit_length()
 c={}
 for j in range(1,n+1):
  if not (mask>>(j-1))&1:continue
  # Enumerate subspaces whose last pivot is j.
  for b in range(1<<(j-1)):
   a=b|(1<<(j-1))
   if a==(1<<n)-1:continue
   p=[i for i in range(j) if (a>>i)&1]
   m=sum(((mask>>i)&1)<<k for k,i in enumerate(p))
   z=q**(sum(p)-comb(len(p),2))
   c[m]=c.get(m,0)+z
 c[0]=1
 return c
@memo(None)
def mu(m,q):
 c={m:1}
 if m:
  for i,v in lower(m,q).items():
   for j,w in mu(i,q).items():c[j]=c.get(j,0)-v*w
 return c
@memo(None)
def H(m,q):
 if not m:return (1,)
 d=m.bit_length()
 h=[abs(mu(m,q)[0])]+[0]*(d-1)
 for j,w in mu(m,q).items():
  s=d-j.bit_length()
  if s<2:continue
  for k,v in enumerate(H(j,q)):
   for l in range(1,s):h[k+l]+=abs(w)*v
 return tuple(h)
def gam(h):
 a=list(h); d=len(a)-1;b=[]
 for i in range(d//2+1):
  b.append(a[i])
  for j in range(d-2*i+1):a[j+i]-=b[-1]*comb(d-2*i,j)
 assert not any(a)
 return b
def score(g):
 z=np.roots([c/g[0]*(g[0]/g[-1])**(i/(len(g)-1)) for i,c in reversed(list(enumerate(g)))])
 if any(abs(a.imag)>abs(a.real)*1e-5 for a in z):return -1
 z=sorted(z.real);return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
rng=Random(5501)
for r in (5,6,7,8,9,10,11,12):
 best=(1.,None,None)
 for q in (2,3,13,257):
  for m in ((1<<(r-1))|v for v in (range(1<<(r-1)) if r<=9 else rng.sample(range(1<<(r-1)),48))):
   g=gam(H(m,q));t=score(g)
   if t<best[0]:best=t,q,m
   if t<0:
    print("candidate",r,q,bin(m),g,flush=True);raise SystemExit
 print(r,best,flush=True)
```
