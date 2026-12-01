```python
from math import comb, prod
import numpy as np
from random import Random
rng=Random(7180)
def calc(s):
 r=len(s)-1;m=(r-1)//2
 pol=[np.array([(-1)**k*comb(n+1-k,k) for k in range(min(m,(n+1)//2)+1)],float) for n in range(r)]
 a=[np.r_[1.,np.zeros(m)]]
 for j in range(1,r+1):
  v=np.zeros(m+1);w=1.
  for i in range(j-1,-1,-1):
   w*= (s[i+1]-s[i])/(s[j]-s[i])
   gap=j-i-1
   f=pol[max(0,gap-(j==r))]
   v+=(-1)**gap*w*np.convolve(a[i],f)[:m+1]
  a.append(v)
 return a[-1]
def quality(g):
 if min(g)<=0:return -2
 z=sorted(np.roots([c/g[0]*(g[0]/g[-1])**(i/(len(g)-1)) for i,c in reversed(list(enumerate(g)))]),key=lambda x:x.real)
 if any(abs(x.imag)>abs(x.real)*1e-6 for x in z):return -1
 return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:])).real
for r in (5,6,7,8,10,12,16,20):
 best=(1.,None); bad=None
 for _ in range(1500):
  a=sorted(rng.choices([1,1,1,2,2,3,4,8,16,64,256,1024],k=r-1))
  d=1;s=[0,1]
  for x in a:d*=x;s.append(s[-1]+d)
  g=calc(s);v=quality(g)
  if v<best[0]:best=(v,a)
  if v<0:bad=(v,a,g);break
 print(r,best,bad,flush=True)
```

