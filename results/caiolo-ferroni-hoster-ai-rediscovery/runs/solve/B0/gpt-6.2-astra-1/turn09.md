```python
from math import comb, log, exp
from functools import lru_cache as memo
from itertools import product
import random,numpy as np
@memo(None)
def gb(n,k,q):
 if k==0 or k==n:return 1
 return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# kind 1: a common projective point; e is page rank minus 1
# kind 0: a direct sum of pages; e is page rank
@memo(80000)
def fh(kind,ps,r):
 if not r:return ((1,),(1,))
 f=[0]*(r+1);h=[0]*r
 for terms in product(*(range(min(e,r-1)+1) for e,q in ps)):
  s=sum(terms)
  if s>=r:continue
  t=tuple((j,q) for j,(e,q) in zip(terms,ps) if j)
  n=1;a=1
  for j,(e,q) in zip(terms,ps):n*=gb(e,j,q);a*=q**j
  def add(k,z):
   d=r-k
   if d==0:return
   coeff=z if d%2 else -z
   lower=fh(0,t,k)[0] if k==s else fh(1,t,k)[0]
   for i,w in enumerate(lower):
    v=coeff*w
    for j in range(i,i+d):h[j]+=v;f[j]+=v
    f[i+d]+=v
  add(s,n*a if kind else n)
  if kind:add(s+1,n)
 return tuple(f),tuple(h)
def gamma(p):
 h=list(p);d=len(h)-1;g=[]
 for i in range(d//2+1):
  a=h[i];g.append(a)
  for j in range(d-2*i+1):h[i+j]-=a*comb(d-2*i,j)
 assert not any(h)
 return g
def score(g):
 if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
 scale=(log(g[0])-log(g[-1]))/(len(g)-1)
 roots=sorted(np.roots([exp(log(v)-log(g[0])+i*scale) for i,v in reversed(list(enumerate(g)))]),key=lambda x:-x.real)
 if any(abs(x.imag)>abs(x.real)*1.e-6 for x in roots):return -1
 return min((v.real-u.real)/v.real for u,v in zip(roots,roots[1:]))
best={}
random.seed(157)
for k in range(2500):
 r=random.randrange(5,14);n=random.randrange(2,5)
 ps=tuple(sorted((random.randrange(1,r),2**random.choice([1,2,4,8,16,32,64])) for i in range(n)))
 if sum(e for e,q in ps)+1<r:continue
 g=gamma(fh(1,ps,r)[1]);v=score(g)
 if v<best.get(r,(2,))[0]:
  best[r]=(v,ps)
  if v<0:print("candidate",r,best[r],g,flush=True);break
 if k in (49,299,999,2499):print(k,best,flush=True)
```

