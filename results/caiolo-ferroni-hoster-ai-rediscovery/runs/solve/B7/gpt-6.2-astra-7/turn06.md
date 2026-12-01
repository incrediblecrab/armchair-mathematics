```python
# A rank-r nested matroid is built by adjoining a coloop at each rank,
# followed by m_r free extensions. A free extension is trunc(M + coloop).
# Track all proper-rank chain counts, then apply flag inclusion-exclusion.
import numpy as np
from math import comb
from functools import lru_cache
import random,time
@lru_cache(None)
def steps(r):
    s=np.arange(1<<(r-1))
    return [(v, (v&((1<<j)-1))|((v&~((1<<j)-1))>>1)) for j in range(r-1) for v in [s[(s&(1<<j))!=0]]]
def N(a,r):
    b=np.zeros_like(a)
    for v,w in steps(r): b[v]+=a[w]
    return b
def build(params,exact=False):
    a=np.ones(1,dtype=object if exact else float)
    for r,m in enumerate(params,1):
        if r==1:continue
        # The old lattice has a unique top of rank r-1.
        a=np.tile(a,2);a+=N(a,r)
        if m:
            z=a.copy()
            for j in range(1,min(r-1,m)+1):
                z=N(z,r)
                a+= (comb(m,j) if exact else float(comb(m,j)))*z
    return a
@lru_cache(None)
def masks(r):
    s=np.arange(1<<(r-2))
    return [[(1<<(r-1))-1-i for i in s if i.bit_count()==k and not(i&(i<<1))] for k in range((r-1)//2+1)]
def gamma(a,r):
    b=a.copy()
    for j in range(r-1):
        v=b.reshape((-1,2,1<<j))
        v[:,1,:]-=v[:,0,:]
    return [sum(b[ix]) for ix in masks(r)]
def rootscore(g):
    z=sorted(np.roots(np.array(g[::-1],dtype=float)/float(max(g))),key=lambda t:t.real)
    if any(abs(v.imag)>1e-7*abs(v) for v in z):return -1
    return min((abs((b-a)/(a+b)) for a,b in zip(z,z[1:])),default=1)
rng=random.Random(384798)
start=time.monotonic(); cnt=0
for r in [5,6,7,8,9,10,11,12]:
    best=(2,None)
    for trial in range(1000 if r<10 else 350):
        p=[rng.choice([0,0,0,1,3,10,100,10000]) for i in range(r)]
        # Normalization to avoid catastrophic subtraction when using doubles:
        # flag counts here are integral and easily checked on any hit.
        g=gamma(build(p),r);s=rootscore(g)
        if s<0 or min(g)<=0:
            e=gamma(build(p,True),r);s=rootscore(e)
            if s<0:print("candidate",p,e,flush=True);raise SystemExit
        if s<best[0]:best=s,p
        cnt+=1
    print(r,best,flush=True)
print(cnt,'cases in',round(time.monotonic()-start,1),'seconds')
```

