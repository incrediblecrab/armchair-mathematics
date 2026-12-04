```python
from pathlib import Path
from itertools import product
from functools import reduce
from operator import or_
from collections import Counter
import pickle
import numpy as np

work = Path("/tmp/three_sector_l_84b9z7")
rows = np.load(work / "sectors.npy").astype(np.int64)
pop = np.array([i.bit_count() for i in range(16)], dtype=np.uint8)
# Try three cyclic seam patterns. Hub=0; middle colors are 1,2,3.
# Endpoint colors are the same cycle shifted by 0, 1, or 2.
# Normalize both sides into their own middle-color frame.
def sidecode(mid, end, M, E):
    extra = M & (15 ^ (1 | (1 << end)))
    z = E & (15 ^ (1 << mid))
    other = [0, 1 + mid % 3, 1 + (mid + 1) % 3]
    label = np.zeros(16, dtype=np.uint8)
    for k, col in enumerate(other, 1):
        label[1 << col] = k
    label[pop >= 2] = 4
    return 5 * (extra != 0).astype(np.uint8) + label[z]

def weaker(x):
    m,e = divmod(x,5)
    return [5*a+b for a in range(m+1)
            for b in (range(5) if e==4 else {0,e})]
down = [sum(1 << (10*a+b) for a,b in product(weaker(i),weaker(j)))
        for i,j in product(range(10),repeat=2)]
sigs = [[] for _ in rows]
flags = []
for b,t,g in rows.tolist():
    flags.append((int(bool(g & 2)), int(bool(g & (1 << ((b-2)*(b-3)//2))))))

for b,t in product((5,6,7),range(4)):
    n = b+t
    ids = np.flatnonzero((rows[:,0]==b)&(rows[:,1]==t))
    off = list(range(3,b-2)) + list(range(b,n))
    adj = np.zeros((len(ids),n),dtype=np.int16)
    for j in range(n):
        for i in range(j):
            a = (rows[ids,2] >> (j*(j-1)//2+i)) & 1
            adj[:,i] |= (a << j).astype(np.int16)
            adj[:,j] |= (a << i).astype(np.int16)
    digit = np.array(list(product(range(4),repeat=len(off))),dtype=np.uint8)
    for s in range(3):
        ml,mr = 1,2
        el,er = 1+s,1+(1+s)%3
        X = np.zeros((n,len(digit)),dtype=np.uint8)
        X[[0,1,2,b-2,b-1]] = np.array([0,ml,el,er,mr],dtype=np.uint8)[:,None]
        if off:
            X[off] = digit.T
        bit = np.left_shift(np.uint8(1),X)
        seen = np.zeros((1<<n,len(digit)),dtype=np.uint8)
        for i in range(n):
            seen[1<<i:2<<i] = seen[:1<<i] | bit[i]
        req = np.array([min(3,i.bit_count()) for i in range(1<<n)],dtype=np.uint8)
        passed = pop[seen] >= req[:,None]
        for ix,N in zip(ids,adj):
            ok = passed[N[off]].all(axis=0) if off else slice(None)
            L = sidecode(ml,el,seen[N[1]],seen[N[2]])
            R = sidecode(mr,er,seen[N[b-1]],seen[N[b-2]])
            vals = np.unique((10*L+R)[ok])
            sigs[ix].append(reduce(or_,(down[v] for v in vals),0))

# A smaller relation is harder to satisfy. Keep incomparable minimal
# signatures per chord-flag class, preserving a representative by index.
groups = {}
for i,S in enumerate(sigs):
    key = (flags[i],tuple(S))
    groups.setdefault(key,i)
minima = {}
for f in sorted(set(flags)):
    keys = sorted((S for F,S in groups if F==f),
                  key=lambda S:sum(x.bit_count() for x in S))
    keep = []
    for S in keys:
        if not any(all((a & b)==a for a,b in zip(T,S)) for T in keep):
            keep.append(S)
    minima[f] = [(S,groups[f,S]) for S in keep]
    print("chords",f,"distinct projected tables",len(keys),
          "minimal",len(keep),"zero in all patterns",(0,0,0) in keep)
print("number of nonempty patterns per sector:",sorted(Counter(
      sum(bool(x) for x in S) for S in sigs).items()))
with (work/"projected.pkl").open("wb") as out:
    pickle.dump((flags,sigs,minima),out)
```
