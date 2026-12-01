```python
from math import comb
from functools import lru_cache as memo
from collections import Counter
import itertools,random,numpy as np
random.seed(778)
@memo(None)
def gb(n,k,q):
 if k==0 or k==n:return 1
 return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def book(u,es,q):
 es=tuple(sorted(e for e in es if e))
 if len(es)==1:u+=es[0];es=()
 return (u,es,q)
@memo(40000)
def sub(u,es,q,cap):
 b=Counter()
 def rec(i,left,ks,n,j):
  if i==len(es):
   b[book(j,ks,q)]+=n
   return
  e=es[i]
  for k in range(min(e,left)+1):rec(i+1,left-k,ks+(k,),n*gb(e,k,q)*q**((u-j)*k),j)
 for j in range(min(u,cap)+1):rec(0,cap-j,(),gb(u,j,q),j)
 return b
@memo(80000)
def fh(u,es,q,r):
 if not r:return ((1,),(1,))
 f=[0]*(r+1);h=[0]*r
 for (j,ks,_),n in sub(u,es,q,r-1).items():
  s=j+sum(ks);d=r-s
  if d%2==0:n=-n
  for i,v in enumerate(fh(j,ks,q,s)[0]):
   nv=n*v
   for k in range(i,i+d):h[k]+=nv;f[k]+=nv
   f[i+d]+=nv
 return tuple(f),tuple(h)
def gamma(p):
 p=list(p);d=len(p)-1;g=[]
 for i in range(d//2+1):
  a=p[i];g.append(a)
  for j in range(d-2*i+1):p[i+j]-=a*comb(d-2*i,j)
 return g
def score(g):
 if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
 roots=sorted(np.roots([float(v/g[0]) for v in g[::-1]]),key=lambda x:-x.real)
 if any(abs(x.imag)>abs(x.real)*1.e-6 for x in roots):return -1
 return min((v.real-u.real)/v.real for u,v in zip(roots,roots[1:]))
best={}
for i in range(2500):
 r=random.randrange(5,14);u=random.randrange(1,r);l=random.randrange(2,5);es=tuple(sorted(random.randrange(1,r) for j in range(l)))
 if u+sum(es)<r:continue
 q=random.choice([2,4,16,256,2**32])
 h=fh(u,es,q,r)[1];g=gamma(h);v=score(g)
 if v<best.get(r,(2,))[0]:
  best[r]=(v,u,es,q)
  if v<0:print('candidate',r,best[r],g,flush=True);break
 if i in (99,499,999,2499):print(i,best,flush=True)
```

