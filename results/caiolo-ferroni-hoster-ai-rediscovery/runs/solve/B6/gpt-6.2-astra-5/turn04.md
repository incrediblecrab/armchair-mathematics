```python
import base64,zlib
src='''from math import comb,prod,log,exp
from functools import lru_cache
import numpy as np
def pmd(s):
 return [(j,{i:prod(s[j]-s[h] for h in range(i))//prod(s[i]-s[h] for h in range(i)) for i in range(j+1)}) for j in range(len(s))]
def pg(r,q):return pmd([sum(q**h for h in range(i)) for i in range(r+1)])
def ag(r,q):return pmd([0]+[q**i for i in range(r)])
def un(r,n):return pmd(list(range(r))+[n])
def mul(A,B,r):
 C=[];ix={}
 for i,(k,d) in enumerate(A):
  for j,(l,e) in enumerate(B):
   if k+l<r or (i==len(A)-1 and j==len(B)-1):
    ix[i,j]=len(C)
    C.append((min(r,k+l),{ix[a,b]:v*w for a,v in d.items() for b,w in e.items() if (a,b) in ix}))
 return C
@lru_cache(None)
def u(n):
 if n<=1:return (1,)
 a=list(u(n-1))+[0]*(n%2==0)
 for j,b in enumerate(u(n-2)):a[j+1]-=b
 return tuple(a)
def gamma(A):
 G=[]
 for i,(k,d) in enumerate(A):
  if i==0:G.append([1]);continue
  last=i==len(A)-1;n=k-last;g=[0]*(n//2+1)
  for j,v in d.items():
   if j==i:continue
   delta=k-A[j][0];t=v if delta%2 else -v
   for b,w in enumerate(u(delta-last)):
    for a,c in enumerate(G[j]):g[a+b]+=t*w*c
  G.append(g)
 return G[-1]
def margin(g):
 if len(g)<3:return 1.
 if min(g)<=0:return -1
 h=(log(g[0])-log(g[-1]))/(len(g)-1)
 a=[log(c)+i*h for i,c in enumerate(g)]
 z=np.roots([exp(v-max(a)) for v in reversed(a)])
 if any(abs(v.imag)>1e-6*abs(v) for v in z):return -max(abs(v.imag)/abs(v) for v in z)
 b=sorted(abs(v) for v in z)
 return min((v-w)/(v+w) for w,v in zip(b,b[1:]))
'''
print(base64.b85encode(zlib.compress(src.encode(),9)).decode())
exec(src)
best=(1,None)
for r in [5,6,7,9,11]:
 for q in [2,13,101]:
  for s in [2,3,r-2,r]:
   for t in [max(2,r-s),r]:
    if s+t<r:continue
    for desc,B in [('pg',pg(t,q)),('ag',ag(t,q)),('bool',un(t,t)),('uniform',un(t,q**2+t)),('bigpg',pg(t,q*q))]:
     g=gamma(mul(pg(s,q),B,r)); b=margin(g)
     if b<best[0]:best=(b,(r,q,s,t,desc,g))
     if b<0:print('candidate',best);raise SystemExit
print(best)
```
