```python
from collections import defaultdict, Counter
from itertools import product
from math import comb
import time

# Store finite-difference coefficient vectors as tuples. Slices at new weight k
# must match the predicted coefficients in every old degree greater than 5-k.
def grow(ix, fs, m, cap=160000):
    D = list(map(sum,ix)); N=len(D)
    tabs=[]
    for k in range(m+1):
        js=tuple(j for j,d in enumerate(D) if d+k>5)
        tab=defaultdict(list)
        for f in fs: tab[tuple(f[j] for j in js)].append(f)
        tabs.append((js,tab))
    out=[]
    def walk(ds):
        k=len(ds)
        if k==m+1:
            if len(out)==cap: raise OverflowError
            out.append(sum(ds,()))
            return
        w=[comb(k,i) for i in range(k)]
        pred=(tuple(map(sum,zip(*(tuple(a*x for x in d) for a,d in zip(w,ds)))))
              if ds else (0,)*N)
        js,tab=tabs[k]
        for f in tab.get(tuple(pred[j] for j in js),()):
            walk(ds+(tuple(x-y for x,y in zip(f,pred)),))
    walk(())
    return [a+(k,) for k in range(m+1) for a in ix],out

cache={():([()],[(0,),(1,)])}
def get(bs):
    if bs not in cache: cache[bs]=grow(*get(bs[:-1]),bs[-1])
    return cache[bs]

def used(ix,f):
    return tuple(any(a[j] and c for a,c in zip(ix,f)) for j in range(len(ix[0])))

targets=((5,5,2),(5,4,3),(4,4,4),(5,5,1,1),(5,4,2,1),(5,3,3,1),
         (5,3,2,2),(4,4,3,1),(4,4,2,2),(4,3,3,2),(3,3,3,3))
t0=time.time()
for bs in targets:
    ix,fs=get(bs[:-1])
    keys=Counter(tuple(c for c,a in zip(f,ix) if sum(a)==5) for f in fs)
    pairs=sum(v*v for v in keys.values())
    if pairs>180000:
        print(bs,'deferred; first two slices',pairs,flush=True)
        continue
    try:
        ix,fs=grow(ix,fs,bs[-1])
    except OverflowError:
        print(bs,'cap reached',flush=True)
        continue
    rel=[f for f in fs if all(used(ix,f))]
    deg=Counter(max(sum(a) for a,c in zip(ix,f) if c) for f in rel)
    print(bs,'all',len(fs),'fully relevant by degree',dict(deg),
          'seconds',round(time.time()-t0,1),flush=True)
```
