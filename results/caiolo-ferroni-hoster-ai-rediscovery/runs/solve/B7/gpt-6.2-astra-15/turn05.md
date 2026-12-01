```python
# Insert the new smallest label after j labels with weight q^j.
# q=1 includes coloop extensions; increasing nested fields allow actual cones.
import numpy as np, random, math, time
from functools import lru_cache
start=time.time()
@lru_cache(None)
def tables(d):
    # old permutations length d, new length d+1; mask = ascent positions
    a=np.arange(1<<max(0,d-1))
    to=[]
    for j in range(d+1):
        keep=(1<<max(0,j-1))-1
        to.append((a&keep) | ((a & ~((1<<j)-1))<<1) | ((1<<j) if j<d else 0))
    return to
def weights(qs):
    a=np.ones(1)
    for d,q in enumerate(qs,1):
        w=np.zeros(1<<d)
        for j,t in enumerate(tables(d)):
            w+=np.bincount(t,weights=a,minlength=len(w))*(q**(j-d))
        a=w/w.max()
    return a
@lru_cache(None)
def select(r):
    T=[i for i in range(1<<(r-2)) if not i&(i>>1)]
    return [np.array([i for i in T if i.bit_count()==k]) for k in range((r-1)//2+1)]
def gamma(qs):
    a=weights(qs);return np.array([a[I].sum() for I in select(len(qs)+1)])
def roots(a):
    s=math.exp((np.log(a[0])-np.log(a[-1]))/(len(a)-1))
    return np.roots((a/a[0]*np.power(s,np.arange(len(a))))[::-1])
rng=random.Random(741)
best=(10,None); worst=(10,None)
for j in range(5000):
    r=rng.randint(5,13)
    # First search unrestricted weights (some don't correspond to matroids).
    qs=[float(rng.choice([1,1,2,4,16,256,2**20])) for _ in range(r-1)]
    valid=all(b>=a for a,b in zip([q for q in qs if q>1],[q for q in qs if q>1][1:]))
    a=gamma(qs);R=roots(a)
    if np.max(abs(R.imag))>1.e-6*np.min(abs(R)):
        print('candidate',valid,qs,a,R);break
    R=sorted(abs(R))
    sep=min(math.log(v/u) for u,v in zip(R,R[1:]))
    if sep<worst[0]:worst=sep,qs
    if valid and sep<best[0]:best=sep,qs
else: print('no candidate, closest valid and unrestricted:',best,worst)
print('time',time.time()-start)
```

