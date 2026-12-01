```python
from functools import lru_cache as memo
from itertools import combinations
from math import comb
from collections import Counter
import random, numpy as np
@memo(None)
def parts(r):
 if not r:return [(0,())]
 out=[]
 for zero,bs in parts(r-1):
  a=1<<(r-1)
  out.append((zero|a,bs));out.append((zero,bs+(a,)))
  for i,b in enumerate(bs):out.append((zero,bs[:i]+(b|a,)+bs[i+1:]))
 return out
@memo(5000)
def upp(g):
 r=len(g);N=1<<r
 nbr=[0]*N;connected=[False]*N
 for s in range(1,N):
  a=s&-s;t=s-a;nbr[s]=nbr[t]|g[a.bit_length()-1]
  v=a
  while True:
   w=v|(nbr[v]&s)
   if w==v:break
   v=w
  connected[s]=v==s
 d=Counter()
 for z,bs in parts(r):
  k=len(bs)
  if k==r or k==0 or not all(connected[b] for b in bs):continue
  h=tuple(sum(1<<j for j,c in enumerate(bs) if c&nbr[b]) & ~(1<<i) for i,b in enumerate(bs))
  d[h,r-k-z.bit_count()]+=1
 return d
@memo(60000)
def H(g,q):
 r=len(g);h=[(-1)**(r+1)]*r
 for (v,k),n in upp(g).items():
  s=r-len(v);n*=q**k*(-1)**(s+1)
  for i,a in enumerate(H(v,q)):
   for j in range(i,i+s+1):h[j]+=a*n
 return h
def gamma(h):
 h=h.copy();d=len(h)-1;g=[]
 for i in range(d//2+1):
  a=h[i];g.append(a)
  for j in range(d-2*i+1):h[i+j]-=a*comb(d-2*i,j)
 assert not any(h)
 return g
def score(g):
 if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
 roots=sorted(np.roots([float(v/g[0]) for v in g[::-1]]),key=lambda x:-x.real)
 if any(abs(x.imag)>abs(x.real)*1.e-6 for x in roots):return -1
 return min((v.real-u.real)/v.real for u,v in zip(roots,roots[1:]))
random.seed(789);best={}
for i in range(320):
 r=random.randrange(5,9);v=[0]*r;p=random.random()
 for a,b in combinations(range(r),2):
  if random.random()<p:v[a]|=1<<b;v[b]|=1<<a
 q=random.choice([2,4,16,256,2**32])
 g=gamma(H(tuple(v),q));s=score(g)
 if s<best.get(r,(2,))[0]:
  best[r]=(s,v,q)
  if s<0:print("candidate",r,best[r],g,flush=True);break
 if i in (9,39,99,199,319):print(i,best,flush=True)
```
