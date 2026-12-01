```python
from functools import cache
from math import comb,log,exp
import numpy as np
from random import Random
rng=Random(32)
@cache
def G(q,n,k):
 if not 0<=k<=n:return 0
 if k==0 or k==n:return 1
 if q==1:return comb(n,k)
 v=1
 for i in range(k):v=v*(q**(n-i)-1)//(q**(i+1)-1) if False else v
 a=b=1
 for i in range(min(k,n-k)):
  a*=q**(n-i)-1;b*=q**(i+1)-1
 return a//b
# Component is a truncated projective geometry (q=1 means Boolean).
# Flag counts factor by ascending rank increments.
def evaluate(q,n,u,p,m,v,r):
 def prof(q,n,u):
  W=[G(q,n,i) if i<u else 1 for i in range(u+1)]
  w=[[0]*(u+1) for i in range(u+1)]
  for i in range(u+1):
   w[i][i]=1
   for j in range(i+1,u+1):
    w[i][j]=(G(q,n-i,j-i) if j<u else 1)*abs(sum((-1)**(j-i+h)*G(q,j-i,h)*q**comb(h,2) for h in range(j-i))) if j<u else abs(sum((-1)**h*G(q,n-i,h)*q**comb(h,2) for h in range(j-i)))
  return W,w
 A,U=prof(q,n,u); B,V=prof(p,m,v)
 @cache
 def h(a,b):
  t=a+b
  if t==0:return (1,)
  z=[(U[0][a]//A[a])*(V[0][b]//B[b])]+[0]*(t-1)
  for c in range(a+1):
   for d in range(b+1):
    j=c+d
    if j>t-2:continue
    k=A[c]*U[c][a]//A[a]*(B[d]*V[d][b]//B[b])
    for i,y in enumerate(h(c,d)):
     for e in range(1,t-j):z[e+i]+=y*k
  return tuple(z)
 def top(a,b):
  return abs(sum((-1)**(c+d-a-b)*U[a][c]*V[b][d] for c in range(a,u+1) for d in range(b,v+1) if c+d<r))
 z=[top(0,0)]+[0]*(r-1)
 for a in range(min(u,r-2)+1):
  for b in range(min(v,r-2-a)+1):
   k=A[a]*B[b]*top(a,b)
   for i,y in enumerate(h(a,b)):
    for e in range(1,r-a-b):z[i+e]+=y*k
 assert z==z[::-1]
 g=[]
 for i in range((r-1)//2+1):
  g.append(z[i]-sum(comb(r-1-2*j,i-j)*y for j,y in enumerate(g)))
 return g
def check(g):
 s=(log(g[0])-log(g[-1]))/(len(g)-1)
 a=[exp(log(v)-log(g[0])+i*s) for i,v in enumerate(g)]
 roots=np.roots(a[::-1])
 return max(abs(roots.imag)/abs(roots))<1e-4
for i in range(4500):
 q,p=[rng.choice([1,1,2,7,127,10007]) for _ in range(2)]
 u,v=[rng.randrange(2,12) for _ in range(2)]
 n=u+rng.choice([0,1,3,7,13] if q>1 else [0,5,10**3,10**7,10**24]);m=v+rng.choice([0,1,3,7,13] if p>1 else [0,5,10**3,10**7,10**24])
 if u+v<5:continue
 r=rng.randint(5,min(15,u+v))
 g=evaluate(q,n,u,p,m,v,r)
 if not check(g):
  print("found",q,n,u,p,m,v,r,g)
  break
else:print("none")
```
