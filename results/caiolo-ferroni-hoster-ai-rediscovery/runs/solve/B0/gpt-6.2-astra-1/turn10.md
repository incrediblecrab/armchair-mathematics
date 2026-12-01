```python
from math import comb,log,exp
from functools import lru_cache as memo
import random,numpy as np
@memo(None)
def gb(n,k,q):
 if k==0 or k==n:return 1
 return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def choose(n,k):return comb(n,k) if 0<=k<=n else 0
@memo(None)
def boolean(j):
 if j==0:return (1,)
 f=[0]*(j+1)
 for t in range(j):
  for i,v in enumerate(boolean(t)):
   n=v*comb(j,t)*(-1)**(j-t+1)
   for a in range(i,i+j-t+1):f[a]+=n
 return tuple(f)
def search(R,q,m,L,k,cap,kind):
 def subs(t,s):
  if kind=='P':return gb(t,s,q)
  if kind=='B':return comb(t,s)
  if kind=='A':return gb(t-1,s-1,q)*q**(t-s) if s else 1
 def size(t):
  if not t:return L
  return L+m*({'P':(q**t-1)//(q-1),'B':t,'A':q**(t-1)}[kind])
 @memo(None)
 def spans(t,j):
  return choose(size(t),j)-sum(subs(t,s)*spans(s,j) for s in range(t))
 @memo(None)
 def calc(t,r):
  if r==0:return (1,), (1,)
  f=[0]*(r+1);h=[0]*r
  def add(j,n,p):
   d=r-j;n*=1 if d%2 else -1
   for i,w in enumerate(p):
    v=n*w
    for a in range(i,i+d):f[a]+=v;h[a]+=v
    f[i+d]+=v
  for s in range(t+1):
   n=subs(t,s)
   for j in range(s,min(s+k,r)):
    add(j,n*spans(s,j),boolean(j))
   j=s+k
   if size(s)-s>=k and j<r:
    add(j,n,calc(s,j)[0])
  return f,h
 h=list(calc(R,cap)[1]);d=len(h)-1;g=[]
 for i in range(d//2+1):
  v=h[i];g.append(v)
  for j in range(d-2*i+1):h[i+j]-=v*comb(d-2*i,j)
 assert not any(h) and min(g)>0
 return g
def score(g):
 if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
 sc=(log(g[0])-log(g[-1]))/(len(g)-1)
 roots=sorted(np.roots([exp(log(v)-log(g[0])+i*sc) for i,v in reversed(list(enumerate(g)))]),key=lambda x:-x.real)
 if any(abs(x.imag)>abs(x.real)*1.e-6 for x in roots):return -1
 return min((v.real-u.real)/v.real for u,v in zip(roots,roots[1:]))
best={}
random.seed(54)
for i in range(2200):
 r=random.randrange(5,16);k=random.randrange(1,r);R=random.randrange(max(1,r-k),r+1)
 kind=random.choice(['P','A','B']);m=random.choice([1,2,4,16,128,2**24]);q=random.choice([2,4,16,256,2**16]);L=random.choice([0,1,2,6,64,2**20])
 if L+m*({'P':(q**R-1)//(q-1),'B':R,'A':q**(R-1)}[kind])<r:continue
 a=(R,q,m,L,k,r,kind);g=search(*a);v=score(g)
 if v<best.get(r,(2,))[0]:
  best[r]=(v,a)
  if v<0:print("candidate",r,best[r],g,flush=True);break
 if i in (99,499,2199):print(i,best,flush=True)
```
