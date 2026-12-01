```python
from math import comb
from functools import lru_cache as memo
from itertools import product
from collections import Counter
import random
random.seed(14)
def B(r):return ('B',r)
def P(r,q):return ('P',r,q) if r>=2 else B(r)
def A(r,q):return ('A',r,q) if r>=2 else B(r)
def C(N,q):return ('C',N[1]+1,N,q) if N[1] else B(1)
def T(r,N):return ('T',r,N) if 1<r<N[1] else (B(r) if r<=1 else N)
def S(N,D):return ('S',N[1]+D[1],N,D) if N[1]*D[1] else (N if N[1] else D)
@memo(None)
def gb(n,k,q):
 if k==0 or k==n:return 1
 return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
@memo(22000)
def sub(N):
 m,r,*z=N
 if m=='B':return {B(j):comb(r,j) for j in range(r+1)}
 if m=='P':return {P(j,z[0]):gb(r,j,z[0]) for j in range(r+1)}
 if m=='A':return {B(0):1,**{A(j,z[0]):gb(r-1,j-1,z[0])*z[0]**(r-j) for j in range(1,r+1)}}
 if m=='T':return {**{u:v for u,v in sub(z[0]).items() if u[1]<r},N:1}
 b=Counter()
 if m=='S':
  for x,n in sub(z[0]).items():
   for y,t in sub(z[1]).items():b[S(x,y)]+=n*t
 if m=='C':
  for u,n in sub(z[0]).items():
   b[u]+=n*z[1]**u[1]
   b[C(u,z[1])]+=n
 return b
@memo(30000)
def FH(N):
 r=N[1]
 if not r:return ((1,),(1,))
 f=[0]*(r+1);h=[0]*r
 for u,n in sub(N).items():
  d=r-u[1]
  if not d:continue
  if d%2==0:n=-n
  for i,v in enumerate(FH(u)[0]):
   nv=n*v
   for j in range(i,i+d):h[j]+=nv;f[j]+=nv
   f[i+d]+=nv
 return tuple(f),tuple(h)
def gamma(p):
 d=len(p)-1;return [p[0],p[1]-d*p[0],p[2]-(d-2)*p[1]+d*(d-3)*p[0]//2]
def score(f):
 a,b,c=gamma(f);return (b*b-4*a*c)/(b*b)
for r in [5,6]:
 for valid in [True,False]:
  best=(1,())
  for i in range(8000):
   if i%20==0:sub.cache_clear();FH.cache_clear()
   e=random.randrange(1,5)
   N=random.choice([P,A])(e,2**random.choice([1,2,4,8,16,32])) if random.randrange(2) else T(e,B(e+random.randrange(100)))
   field=N[2] if N[0] in ('P','A') else 1
   while N[1]<r:
    q=2**random.choice([1,2,4,8,16,32,64,128])
    if random.randrange(5)==0:N=S(B(1),N)
    else:
     if valid:q=max(field,q)
     N=C(N,q);field=q
   s=score(FH(N)[1])
   if s<best[0]:best=(s,N)
   if s<0:break
  print(r,valid,best,flush=True)
```
