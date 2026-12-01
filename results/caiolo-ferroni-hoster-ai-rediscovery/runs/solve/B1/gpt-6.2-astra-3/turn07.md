```python
from functools import cache
from math import comb
from random import Random
from itertools import product
import numpy as np
rng=Random(8324)
R=9
# A composition is encoded by marking its partial sums as bits (last sum included).
S=[tuple(i+1 for i in range(R-1) if m>>i&1) for m in range(1<<(R-1))]
def mask(s):
 return sum(1<<(i-1) for i in s)
def split(s):
 prev=0
 opts=[]
 for i in s:opts.append(range(i-prev+1));prev=i
 for inc in product(*opts):
  a=b=0;A=[];B=[]
  for i,t in zip(s,inc):
   c=a+t;d=i-c
   if c>a:A.append(c)
   if d>b:B.append(d)
   a,b=c,d
  yield mask(A),mask(B)
D=[list(split(s)) for s in S]
def pr(X,Y,r):
 a,A=X;b,B=Y
 C=[]
 for m,s in enumerate(S):
  if s and s[-1]>=r:
   C.append(0 if s[-1]>r else C[m^(1<<(r-1))])
  else:C.append(sum(A[i]*B[j] for i,j in D[m]))
 return r,C
@cache
def G(q,n,k):
 if q==1:return comb(n,k)
 a=b=1
 for i in range(k):
  a*=q**(n-i)-1;b*=q**(i+1)-1
 return a//b
def build(q,n,r):
 C=[]
 for m,s in enumerate(S):
  if s and s[-1]>=r:
   C.append(0 if s[-1]>r else C[m^(1<<(r-1))]);continue
  t=0;v=1
  for i in s:v*=G(q,n-t,i-t);t=i
  C.append(v)
 return r,C
def chk(X):
 r,A=X
 if r<5:return False
 a=A[:1<<(r-1)]
 for i in range(r-1):
  for m in range(1<<(r-1)):
   if m>>i&1:a[m]-=a[m^(1<<i)]
 g=[0]*((r-1)//2+1)
 for t in range(1<<(r-2)):
  if not t & (t<<1):g[t.bit_count()]+=a[-1-t]
 if len(g)==3:return g if g[1]**2<4*g[0]*g[2] else False
 if len(g)==4:
  d,c,b,a=g
  return g if b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d<0 else False
 from math import exp,log
 s=(log(g[0])-log(g[-1]))/(len(g)-1)
 roots=np.roots([exp(log(v)-log(g[0])+i*s) for i,v in enumerate(g)][::-1])
 return g if max(abs(roots.imag)/abs(roots))>1e-5 else False

pool=[]
for q in (1,2,19,1009,100003):
 for r in (1,2,3,4,5,7,9):
  for n in ((r,r+5,r+1000,10**9) if q==1 else (r,r+1,r+5)):
   pool.append((build(q,n,r),(q,n,r)))
n0=len(pool)
for z in range(14000):
 X,x=rng.choice(pool);Y,y=rng.choice(pool)
 if rng.random()<.30:Y,y=X,x
 r=rng.randint(max(2,min(R,X[0]+Y[0])-rng.randrange(0,5)),min(R,X[0]+Y[0]))
 Z=pr(X,Y,r);desc=(x,y,r)
 g=chk(Z)
 if g:print("FOUND",desc,g,flush=True);break
 if rng.random()<.65:
  if len(pool)<n0+180:pool.append((Z,desc))
  else:pool[rng.randrange(n0,len(pool))]=(Z,desc)
 if z%2000==0:print("step",z,flush=True)
else:print("none")
```
