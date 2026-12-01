```python
from pathlib import Path
src = r'''
from math import comb
from functools import lru_cache
import numpy as np
# All polys are tuples, low degree first
def gamma(h):
    a=list(h); d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1): a[i+j]-=g[-1]*comb(d-2*i,j)
    assert not any(a)
    return tuple(g)
def rootscore(g):
    if len(g)<3: return 0
    a=np.array([v/g[0] for v in g])
    z=np.roots(a[::-1])
    return max(abs(z.imag)/(1e-300+abs(z)))
@lru_cache(None)
def binom(n,k):return comb(n,k) if 0<=k<=n else 0
# A truncation of a direct sum of uniform matroids
@lru_cache(None)
def uniformprod(parts,r):
    # normal form: sorted parts (rank,size)
    if r==0:return (1,)
    if r==1:return (1,)
    import itertools
    subs=[]
    for a in itertools.product(*(range(min(d,r-1)+1) for d,n in parts)):
        k=sum(a)
        if k>=r:continue
        count=1; minor=[]; lower=[]; b=0
        for i,(d,n) in zip(a,parts):
            if i<d:
                count*=binom(n,i); minor.append((d-i,n-i)); b+=i
            else:
                lower.append((d,n))
        if b:lower.append((b,b))
        subs.append((k,count,tuple(sorted(minor)),tuple(sorted(lower))))
    # abs mobius above each flat via truncation of product characteristic
    ans=[0]*r
    for k,c,minor,lower in subs:
        if k==r-1:continue
        m=truncmu(minor,r-k)
        h=uniformprod(lower,k)
        if not k:ans[0]=m
        for i,v in enumerate(h):
            for j in range(1,r-k):ans[i+j]+=c*m*v
    return tuple(ans)
@lru_cache(None)
def truncmu(parts,r):
    # coefficient of z^(r-1) in prod absolute Whitney polys / (1+z)
    vals=[1]+[0]*(r-1)
    for d,n in parts:
        row=[comb(n,k) if k<d else comb(n-1,d-1) for k in range(min(r-1,d)+1)]
        vals=[sum(vals[i-j]*row[j] for j in range(min(i,len(row)-1)+1)) for i in range(r)]
    return sum(vals[i]*(-1)**(r-1-i) for i in range(r))
'''
Path('searchchow.py').write_text(src)
from searchchow import *
import random, time
t=time.perf_counter(); rng=random.Random(631); best=1000
for it in range(500):
    k=rng.choice([2,2,2,3])
    parts=tuple(sorted((d,d+rng.choice([0,1,3,7,30,300,10000000])) for d in [rng.randrange(1,8) for _ in range(k)]))
    R=sum(d for d,n in parts)
    if R<5:continue
    r=rng.randint(5,min(14,R))
    h=uniformprod(parts,r);g=gamma(h); s=rootscore(g)
    if s>1e-5:
        print(parts,r,h,g,s);break
    z=sorted(np.roots(np.array([v/g[0] for v in g])[::-1]).real)
    gap=min((a/b-1 for a,b in zip(z,z[1:])),default=1000)
    if gap<best: best,rec=gap,(parts,r,g)
else: print('smallest relative gap',best,rec)
print(time.perf_counter()-t)
```
