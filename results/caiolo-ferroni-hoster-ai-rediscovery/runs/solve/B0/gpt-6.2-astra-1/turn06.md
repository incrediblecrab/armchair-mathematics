```python
from math import comb
from functools import lru_cache as memo
import random,numpy as np
@memo(None)
def gb(n,k,q):
 if k<0 or k>n:return 0
 if k==0 or k==n:return 1
 return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def add(f,h,d,n,v):
 if d%2==0:n=-n
 for i,a in enumerate(v):
  a*=n
  for j in range(i,i+d):f[j]+=a;h[j]+=a
  f[i+d]+=a
@memo(None)
def pb(j,m,q):
 r=j+m
 if not r:return (1,)
 f=[0]*(r+1);h=[0]*r
 for i in range(j+1):
  for l in range(m+1):
   if i+l<r:add(f,h,r-i-l,gb(j,i,q)*comb(m,l),pb(i,l,q))
 return tuple(f)
def ext(R,k,q,n,r):
 fs={}
 for s in range(k,r+1):
  f=[0]*(s+1);h=[0]*s
  ambient=R if s==r else s
  for j in range(s):
   for t in range(max(0,j+k-ambient),min(j,k)+1):
    b=gb(k,t,q)*gb(ambient-k,j-t,q)*q**((k-t)*(j-t))
    if t==k:add(f,h,s-j,b,fs[j])
    else:
     for m in range(min(s-j-1,k-t-1,n)+1):
      add(f,h,s-j-m,b*comb(n,m),pb(j,m,q))
  fs[s]=tuple(f)
 return h
def gamma(h):
 d=len(h)-1;g=[]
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
random.seed(650);best={}
for i in range(1600):
 r=random.randrange(5,16);R=r+random.randrange(3)
 k=random.randrange(2,r+1);q=random.choice([2,4,16,256,2**16])
 n=random.randrange(1,12)*q**random.randrange(1,r+2)
 g=gamma(ext(R,k,q,n,r));v=score(g)
 if v<best.get(r,(2,))[0]:
  best[r]=(v,R,k,q,n)
  if v<0:print("candidate",r,best[r],g,flush=True);break
 if i in (99,499,1599):print(i,best,flush=True)
```
