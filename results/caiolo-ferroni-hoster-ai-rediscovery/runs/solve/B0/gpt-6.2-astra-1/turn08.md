```python
from math import comb
from functools import lru_cache
from itertools import product
import random, numpy as np
@lru_cache(None)
def gb(n,k,q):
 if k==0 or k==n:return 1
 return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

def compute(es,bs,q):
 m=len(es); L=[]
 for a in product(*(range(e+1) for e in es)):
  s=0;defect=0;ii=-1
  for i,t in enumerate(a):
   s+=t
   if s-bs[i]>=defect:defect=s-bs[i];ii=i
  if any(a[j]!=es[j] for j in range(ii+1)):continue
  L.append((s-defect,a))
 L.sort()
 fs=[]
 for r,a in L:
  if not r:fs.append([1]);continue
  h=[0]*r;f=[0]*(r+1)
  for (j,b),p in zip(L,fs):
   if j>=r:break
   n=1;left=0;exp=0
   for x,y in zip(a,b):
    if x<y:break
    n*=gb(x,y,q);exp+=left*y;left+=x-y
   else:
    d=r-j;n*=q**exp*(1 if d%2 else -1)
    for i,t in enumerate(p):
     v=n*t
     for k in range(i,i+d):h[k]+=v;f[k]+=v
     f[i+d]+=v
  fs.append(f)
 d=len(h)-1;g=[]
 for i in range(d//2+1):
  v=h[i];g.append(v)
  for j in range(d-2*i+1):h[i+j]-=v*comb(d-2*i,j)
 assert not any(h) and min(g)>0
 return g

def score(g):
 if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
 from math import log,exp
 scale=(log(g[0])-log(g[-1]))/(len(g)-1)
 roots=sorted(np.roots([exp(log(v)-log(g[0])+i*scale) for i,v in reversed(list(enumerate(g)))]),key=lambda x:-x.real)
 if any(abs(x.imag)>abs(x.real)*1.e-6 for x in roots):return -1
 return min((v.real-u.real)/v.real for u,v in zip(roots,roots[1:]))
best={}
random.seed(7301)
for k in range(2400):
 r=random.randrange(5,15)
 m=random.choice([2,2,3,3,4]);bs=sorted(random.sample(range(1,r),m-1))+[r]
 es=[y-x+random.randrange(0,5) for x,y in zip([0]+bs,bs)]
 q=random.choice([1,2,3,16,256,2**24])
 g=compute(es,bs,q);v=score(g)
 if v<best.get(r,(2,))[0]:
  best[r]=(v,es,bs,q)
  if v<0:print("candidate",r,best[r],g,flush=True);break
 if k in (49,199,599,1299,2399):print(k,best,flush=True)
```
