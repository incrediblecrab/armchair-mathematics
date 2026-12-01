```python
from functools import lru_cache as memo
from math import comb
from collections import Counter
import numpy as np, random
random.seed(8721)
def B(r):return ('B',r)
def P(r,q):return ('P',r,q) if r>=2 else B(r)
def K(r):return ('K',r) if r>=2 else B(r)
def S(A,D):
 if A[1]==0:return D
 if D[1]==0:return A
 if A[0]==D[0]=='B':return B(A[1]+D[1])
 a,d=sorted([A,D])
 return ('S',a[1]+d[1],a,d)
def T(r,A):
 if r>=A[1]:return A
 if r<=1:return B(r)
 if A[0]=='T':A=A[2]
 return ('T',r,A)
def C(A,q):
 if A[1]<=1 or (A[0]=='P' and A[2]==q):return P(A[1]+1,q)
 return ('C',A[1]+1,A,q)
@memo(None)
def gb(n,k,q):
 if k==0 or k==n:return 1
 return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
@memo(40000)
def sub(A):
 m,r,*z=A
 if m=='B':return {B(j):comb(r,j) for j in range(r+1)}
 if m=='P':return {P(j,z[0]):gb(r,j,z[0]) for j in range(r+1)}
 if m=='T':return {**{u:v for u,v in sub(z[0]).items() if u[1]<r},A:1}
 b=Counter()
 if m=='K':
  for k in range(1,r+2):
   for u,n in sub(K(max(0,r-k))).items():b[S(K(k-1),u)]+=n*comb(r,k-1)
 if m=='S':
  for x,n in sub(z[0]).items():
   for y,t in sub(z[1]).items():b[S(x,y)]+=n*t
 if m=='C':
  for u,n in sub(z[0]).items():
   b[u]+=n*z[1]**u[1]
   b[C(u,z[1])]+=n
 return b
@memo(80000)
def FH(A):
 r=A[1]
 if not r:return ((1,),(1,))
 f=[0]*(r+1);h=[0]*r
 for u,n in sub(A).items():
  d=r-u[1]
  if not d:continue
  if d%2==0:n=-n
  for i,v in enumerate(FH(u)[0]):
   nv=n*v
   for j in range(i,i+d):h[j]+=nv;f[j]+=nv
   f[i+d]+=nv
 return tuple(f),tuple(h)
def gamma(p):
 p=list(p);d=len(p)-1;g=[]
 for i in range(d//2+1):
  a=p[i];g.append(a)
  for j in range(d-2*i+1):p[i+j]-=a*comb(d-2*i,j)
 assert not any(p)
 return g
def check(A):
 g=gamma(FH(A)[1])
 if len(g)<3:return 1
 if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
 roots=sorted(np.roots([float(v/g[0]) for v in g[::-1]]),key=lambda x:-x.real)
 if any(abs(x.imag)>abs(x.real)*1.e-6 for x in roots):return -1
 return min((v.real-u.real)/v.real for u,v in zip(roots,roots[1:]))
print('base',FH(K(5)),FH(T(3,B(4))),flush=True)
rng=random
def build(r,l=0):
 i=rng.randrange(10) if r>=2 and l<4 else rng.randrange(3)
 q=rng.choice([2,4,8,16,128,1024,65536])
 if i==0:return P(r,q)
 if i==1:return T(r,B(rng.choice([r,r+1,2*r,10*r,100*r])))
 if i==2:return B(r)
 if i<=4:return C(build(r-1,l+1),q)
 if i<=6:return T(r,build(r+1+rng.randrange(2),l+1))
 k=rng.randrange(1,r);return S(build(k,l+1),build(r-k,l+1))
best={}
for i in range(3500):
 r=rng.randint(5,11);a=build(r)
 v=check(a)
 if v<best.get(r,(2,))[0]:
  best[r]=(v,a)
  if v<0:print("candidate",a,gamma(FH(a)[1]),flush=True);break
 if i in (99,499,999,1999,3499):print(i,best,flush=True)
```

