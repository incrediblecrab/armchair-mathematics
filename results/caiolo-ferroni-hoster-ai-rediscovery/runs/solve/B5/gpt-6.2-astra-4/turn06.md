```python
import numpy as np, itertools, time
from functools import lru_cache
rng=np.random.default_rng(9541)
N=13
# Inserting largest letter j at place k alters the descent mask deterministically.
@lru_cache(None)
def maps(j):
    old=np.arange(1<<max(0,j-2))
    ans=[]
    for k in range(j):
        low=(1<<max(0,k-1))-1
        new=(old&low) | ((old>>k)<<(k+1))
        if k<j-1: new|=1<<k
        ans.append(new)
    return ans
@lru_cache(None)
def masks(n,r):
    tail=((1<<(n-1))-1)^((1<<(r-1))-1)
    return [[t|tail for t in range(1<<(r-2)) if not t&(t<<1) and t.bit_count()==k] for k in range((r-1)//2+1)]
def gammas(n,U):
    W=np.ones((len(U),1))
    for j in range(2,n+1):
        V=np.zeros((len(U),1<<(j-1)))
        for k,idx in enumerate(maps(j)):
            # maps are two-to-one at interior insertions; partition to avoid repeated indices
            if 0<k<j-1:
                b=np.arange(len(idx)) & (1<<(k-1))!=0
                for c in (b,~b): V[:,idx[c]]+=W[:,c]*U[:,j-2,None]**(j-1-k)
            else: V[:,idx]+=W*U[:,j-2,None]**(j-1-k)
        W=V
    return W
def score(g):
    if min(g)<=0: return 100,False
    a=np.log(g); a-=a[0]; a-=np.linspace(0,a[-1],len(a))
    z=np.sort(np.roots(np.exp(a[::-1])))
    return min(abs(z[:-1]/z[1:]-1)),max(abs(z.imag)/abs(z))>1.e-6
start=time.time(); best=(100,None); count=0
while time.time()-start<70 and count<250000:
    n=int(rng.integers(6,N+1)); B=96
    E=rng.choice([0,0,1,2,4,8,16,24,32],size=(B,n-1))
    U=np.exp2(-E.astype(float))
    W=gammas(n,U)
    for r in range(max(5,n-4),n+1):
        G=np.array([W[:,idx].sum(axis=1) for idx in masks(n,r)]).T
        for e,g in zip(E,G):
            if min(g)<1e-265: continue
            s,b=score(g);count+=1
            if s<best[0]: best=s,(list(map(int,e)),r,list(g/g[0]))
            if b: print('candidate',n,r,e,g);raise SystemExit
print("searched",count,"closest",best)
```


