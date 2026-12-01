```python
from math import comb, log, exp
from functools import cache
from random import Random
import numpy as np
rng=Random(73077)
R=10
sets=[tuple(i+1 for i in range(R-1) if m>>i&1) for m in range(1<<(R-1))]
def mask(s):return sum(1<<(i-1) for i in set(s) if i>0)
# q-cone: before first apex-containing flat choose a section of the last projected flat.
CC=[[(s[k-1] if k else 0,mask(s[:k]+tuple(i-1 for i in s[k:]))) for k in range(len(s)+1)] for s in sets]
def norm(r,A):
 for m in range(1<<(r-1),len(A)):A[m]=A[m^(1<<(r-1))] if m<1<<r else 0
 return A
def cone(r,A,q,s):
 Q=[q**j for j in range(R+1)]
 return norm(s,[sum(Q[j]*A[n] for j,n in CC[m]) if m<1<<(s-1) else 0 for m in range(len(A))])
def check(r,A):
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
 s=(log(g[0])-log(g[-1]))/(len(g)-1)
 z=np.roots([exp(log(v)-log(g[0])+i*s) for i,v in enumerate(g)][::-1])
 return g if max(abs(z.imag)/abs(z))>1e-4 else False
# At q=1 this is adjoining a coloop. Larger q requires realizability over F_q.
# First search combinatorial parameters; check field constraints if a witness appears.
pool=[(1,norm(1,[1]*len(sets)),())]
for z in range(35000):
 r,A,D=rng.choice(pool)
 s=max(2,min(R,r+rng.choice([1,1,1,1,1,0,0,-1])))
 q=rng.choice([1,1,1,2,4,8,32,256,2**16,2**32])
 B=cone(r,A,q,s);E=D+((q,s),)
 g=check(s,B)
 if g:print("found",E,g,flush=True);break
 if len(E)<25:
  if len(pool)<350:pool.append((s,B,E))
  else:pool[rng.randint(1,349)]=(s,B,E)
else:print("no cone candidates")
```

