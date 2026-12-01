```python
from math import comb
from functools import lru_cache as cache
import numpy as np
from collections import defaultdict
L=[()]; ix={():0}; R=[0]
def node(c):
 k=tuple(sorted((i,n) for i,n in c.items() if n))
 if k not in ix:
  ix[k]=len(L);L.append(k);R.append(max(R[i] for i,n in k)+1)
 return ix[k]
def sub(t):return L[t]+((t,1),)
@cache(None)
def cone(t,q):
 c=defaultdict(int)
 for u,n in sub(t):
  c[u]+=n*q**R[u]
  if u!=t:c[cone(u,q)]+=n
 return node(c)
@cache(None)
def trunc(t):
 if R[t]<2:return 0
 return node({i:n for i,n in L[t] if R[i]<R[t]-1})
@cache(None)
def mu(t):
 c={t:1}
 for u,n in L[t]:
  for i,m in mu(u).items():c[i]=c.get(i,0)-n*m
 return c
@cache(None)
def H(t):
 if not t:return (1,)
 m=mu(t);r=R[t];a=[abs(m[0])]+[0]*(r-1)
 for u,n in m.items():
  if r-R[u]<2:continue
  for i,v in enumerate(H(u)):
   for j in range(1,r-R[u]):a[i+j]+=abs(n)*v
 return tuple(a)
def gamma(t):
 a=list(H(t));d=len(a)-1;b=[]
 for i in range(d//2+1):
  v=a[i];b.append(v)
  for j in range(d-2*i+1):a[i+j]-=v*comb(d-2*i,j)
 assert not any(a)
 return b
def score(t):
 g=gamma(t);z=np.roots([c/max(g) for c in g[::-1]])
 if any(abs(x.imag)>abs(x.real)*1e-5 for x in z):return -1
 z=sorted(z.real);return min((abs((a-b)/(a+b)) for a,b in zip(z,z[1:])),default=1)
from itertools import combinations_with_replacement
best=[]
for r in range(5,12):
 for seq in combinations_with_replacement([1,2,4,16,256,65536],r-1):
  # Ignore sequences needing combinatorially too many types.
  if len(set(seq))>3:continue
  t=cone(0,1)
  for q in seq:t=cone(t,q)
  best.append((score(t),seq))
 print(r,sorted(best)[:2],len(L),flush=True)
 if min(best)[0]<0:break
```

