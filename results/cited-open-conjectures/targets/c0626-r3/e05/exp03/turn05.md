```python
from itertools import permutations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from math import comb, factorial
import numpy as np
import os, pickle, tempfile

# Classify all obstructions to the r=0 test with >=21 triples on <=14
# positive triple cells. The 21-triple layers with m=13,14 were empty.
perms = [p for p in permutations(range(4)) if (p[0]^p[1])==(p[2]^p[3])==1]
def rowmaps(radix):
    return [[sum(((a//radix**i)%radix)*radix**p[i] for i in range(4))
             for a in range(radix**4)] for p in perms]
bm, tm = rowmaps(2), rowmaps(3)
def sortedcols(c):
    return tuple(v for pair in sorted(tuple(sorted(c[i:i+2])) for i in (0,2,4))
                 for v in pair)
@lru_cache(maxsize=200000)
def canon(c):
    return min(sortedcols(tuple(f[a] for a in c)) for f in tm)
def weight(c,maps):
    pairs = list(zip(c[::2],c[1::2]))
    w = len({sortedcols(tuple(f[a] for a in c)) for f in maps})*6*2**sum(a!=b for a,b in pairs)
    for n in Counter(pairs).values():
        w //= factorial(n)
    return w
def unpack(c):
    return tuple((v//3**i)%3 for v in c for i in range(4))
def pack(x):
    return tuple(sum(x[j+i]*3**i for i in range(4)) for j in range(0,24,4))
def adjust(c,h,sign):
    j,i = divmod(h,4)
    return c[:j]+(c[j]+sign*3**i,)+c[j+1:]

A = np.zeros((6,24),dtype=np.int16)
for h in range(24):
    j,i = divmod(h,4)
    A[0,h] = 1
    A[1+i//2,h] = 1-2*(i%2)
    A[3+j//2,h] = 1-2*(j%2)
def kernel(C):
    B = A[:,C].copy()%3
    piv = []
    for j in range(len(C)):
        d = len(piv)
        nz = np.flatnonzero(B[d:,j])
        if not len(nz): continue
        v = d+int(nz[0])
        B[[d,v]] = B[[v,d]]
        B[d] = B[d]*B[d,j]%3
        f = B[:,j].copy()
        f[d] = 0
        B = (B - f[:,None]*B[d])%3
        piv.append(j)
    free = sorted(set(range(len(C)))-set(piv))
    K = np.zeros((len(free),len(C)),dtype=np.int16)
    K[:,free] = np.eye(len(free),dtype=np.int16)
    K[:,piv] = -B[:len(piv),free].T%3
    return K
@lru_cache(None)
def vec(d):
    return ((np.arange(3**d)[:,None]//(3**np.arange(d)))%3).astype(np.int16)

bad = set()
pairs = [(a,b) for a in range(16) for b in range(a,16)]
double = {m:np.array([v for v in range(1<<m) if v.bit_count()==21-m],
                     dtype=np.int32) for m in (11,12)}
for p in combinations_with_replacement(pairs,3):
    c = sum(p,())
    m = sum(q.bit_count() for q in c)
    if m not in double: continue
    if any(sortedcols(tuple(f[a] for a in c))<c for f in bm): continue
    C = [4*j+i for j,v in enumerate(c) for i in range(4) if (v>>i)&1]
    K = kernel(C)
    Z = (vec(len(K))@K)%3
    Z = Z[Z.sum(axis=1)==15]
    good = np.zeros(1<<m,dtype=bool)
    good[(Z==2).astype(np.int32)@(1<<np.arange(m,dtype=np.int32))] = True
    for i in range(m):
        V = good.reshape(-1,2,1<<i)
        V[:,1,:] |= V[:,0,:]
    for v in double[m][~good[double[m]]]:
        x = [0]*24
        for i,h in enumerate(C):
            x[h] = 1+((int(v)>>i)&1)
        bad.add(canon(pack(x)))

layers = {}
h = 21
while bad:
    layers[h] = sorted(bad)
    stats, counts, paircounts = Counter(), Counter(), Counter()
    extensions = set()
    for c in bad:
        x = unpack(c)
        m = sum(v>0 for v in x)
        stats[m] += 1
        counts[m] += weight(c,tm)
        paircounts[sum(v==80 for v in c)] += 1  # 80=(2222)_3
        extensions.update(canon(adjust(c,j,1)) for j,v in enumerate(x)
                          if v<2 and (v or m<14))
    print("triple total",h,"orbits / labelled by support:",dict(stats),dict(counts),
          "orbits by number of all-double columns:",dict(paircounts),flush=True)
    if h==21:
        assert counts=={11:5808,12:14112}
    # A 15-hit survives in some one-triple deletion since h+1 > 15.
    bad = {c for c in extensions
           if all(canon(adjust(c,j,-1)) in bad for j,v in enumerate(unpack(c)) if v)}
    h += 1
print("first empty layer:",h)
print("21-triple representatives, encoded as six base-3 columns:",layers[21][:12])
fd,name = tempfile.mkstemp(prefix="egz_tripobs_",suffix=".pkl",dir=".")
with os.fdopen(fd,"wb") as f:
    pickle.dump(layers,f)
print("obstruction file:",name)
```
