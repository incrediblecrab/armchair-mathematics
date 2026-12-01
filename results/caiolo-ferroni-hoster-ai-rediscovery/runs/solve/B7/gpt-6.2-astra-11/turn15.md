```python
from math import comb,log,exp
from random import Random
from functools import lru_cache
import numpy as np
# Paving matroids: the (r-1)-subsets are partitioned by their hyperplanes.
# All proper flats of rank <r-1 are Boolean; hyperplanes are uniform.
# Compute the gamma vector as the formal mixture of equal-block-size designs.
@lru_cache(None)
def boolean(j):
    if not j:return (1,)
    return recur([tuple(comb(j,k)*v for v in boolean(k)) for k in range(j)],j)[0]
def recur(A,r):
    h=[0]*r;f=[0]*(r+1)
    for k,row in enumerate(A):
        sg=(-1)**(r-k+1)
        for i,v in enumerate(row):
            for j in range(r-k):h[i+j]+=sg*v
            f[r-k+i]+=sg*v
    for i,b in enumerate(h):f[i]+=b
    return tuple(f),tuple(h)
@lru_cache(None)
def vec(r,n,s):
    A=[tuple(comb(n,k)*v*comb(s,r-1) for v in boolean(k)) for k in range(r-1)]
    f=recur([tuple(comb(s,k)*v for v in boolean(k)) for k in range(r-1)],r-1)[0]
    A.append([comb(n,r-1)*v for v in f])
    _,h=recur(A,r)
    g=[]
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(b*comb(r-1-2*j,i-j) for j,b in enumerate(g)))
    return g
def check(g):
    if min(g)<=0:return -2
    l=np.array([log(v) for v in g]);l+=np.arange(len(g))*(l[0]-l[-1])/(len(g)-1)
    z=sorted(np.roots(np.exp(l-max(l))[::-1]),key=abs)
    if any(abs(a.imag)>abs(a)*1e-5 for a in z):return -1
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(1,);rng=Random(513);cnt=0;bad=0;examples=[]
for r in range(5,20):
    for n in (r+10,100,1000,100000):
        for it in range(360):
            # Dominant blocks with size too close to n can't cover all
            # (r-1)-subsets. Try individual relaxations as well as designs.
            s=rng.randint(r-1,n-1); t=rng.randint(r-1,n-1)
            g=vec(r,n,s);h=vec(r,n,t)
            # weight of s-blocks in the formal mixture of equal-size designs.
            c,d=(comb(s,r-1),comb(n,r-1)) if it%3==0 else (rng.randint(0,100),100)
            if it%3==0:t=r-1;h=vec(r,n,t)
            v=[g[i]*c*comb(t,r-1)+h[i]*(d-c)*comb(s,r-1) for i in range(len(h))]
            sep=check(v);cnt+=1
            if sep<0:
                bad+=1
                if len(examples)<5: examples.append((r,n,s,t,c,d,sep))
            elif sep<best[0]:best=(sep,r,n,s,t)
print(cnt,bad,examples,best)
```
