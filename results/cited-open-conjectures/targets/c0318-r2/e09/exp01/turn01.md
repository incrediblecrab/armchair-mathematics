```python
from pathlib import Path
from functools import cache
from itertools import combinations
from math import comb
import tempfile, shutil
import numpy as np

work = Path(tempfile.mkdtemp(prefix="kalai15_three_stars_", dir=".")).resolve()
n = 15
edges = [(i,j) for i in range(n) for j in range(i+2,n) if (i,j)!=(0,n-1)]
bit = {e:1<<k for k,e in enumerate(edges)}

@cache
def triang(i,j):
    if j-i <= 1:
        return (0,)
    out = []
    for k in range(i+1,j):
        sides = bit.get((i,k),0) | bit.get((k,j),0)
        out.extend(sides | l | r for l in triang(i,k) for r in triang(k,j))
    return tuple(out)

T = triang(0,n-1)
M = comb(24,12)//13
assert len(T)==len(set(T))==742900 and all(t.bit_count()==12 for t in T)
cross = [sum(bit[f] for f in edges if i<f[0]<j<f[1] or f[0]<i<f[1]<j)
         for i,j in edges]
@cache
def valid(t):
    if not t:
        return True
    b = t & -t
    return not (cross[b.bit_length()-1] & t) and valid(t^b)
assert all(valid(t) for t in T)
valid.cache_clear()

A,B,C = (bit[e] for e in [(1,14),(0,2),(5,7)])
typ = np.fromiter((int(bool(t&A))+2*bool(t&B)+4*bool(t&C) for t in T),
                  dtype=np.uint8,count=len(T))
hist = np.bincount(typ,minlength=8)
assert hist.tolist()==[236436,149226,149226,0,90440,58786,58786,0]
assert hist[1]+hist[5]==hist[2]+hist[6]==hist[4]+hist[5]+hist[6]==M
F = [sum(bit[e] for e in edges if v in e) for v in (5,7)]
fans = [T.index(f) for f in F]
assert all(typ[i]==4 for i in fans)
for v,f in zip((5,7),F):
    ear = bit[v-1,v+1]
    assert all(bool(t&ear)==(not bool(t&f)) for t in T)

mask64 = (1<<64)-1
words = np.empty((len(T),2),dtype=np.uint64)
words[:,0] = np.fromiter((t&mask64 for t in T),dtype=np.uint64,count=len(T))
words[:,1] = np.fromiter((t>>64 for t in T),dtype=np.uint64,count=len(T))
np.save(work/"words.npy",words)
np.save(work/"types.npy",typ)
np.save(work/"edges.npy",np.array(edges,dtype=np.int16))
np.save(work/"fans.npy",np.array(fans,dtype=np.int32))

# Reserve the two C-free bins before matching; all four choices are outsiders to C.
rng = np.random.default_rng(150567)
aa,bb = (np.flatnonzero(typ==k) for k in (1,2))
critical = []
while len(critical)<2:
    a,b = int(rng.choice(aa)),int(rng.choice(bb))
    if T[a]&T[b] or any(a==x or b==y for x,y in critical):
        continue
    critical.append((a,b))
np.save(work/"critical.npy",np.array(critical,dtype=np.int32))
print("Work directory:",work)
print("Compiler:",shutil.which("g++") or shutil.which("clang++"))
print("M:",M,"type counts [none,A,B,AB,C,AC,BC,ABC]:",hist.tolist())
print("Fan IDs:",fans,"reserved C-free bins:",critical)
print("Compatible critical selections (occupied bins, IDs):")
from itertools import product
for p in product([None,fans[0]],[None,fans[1]],[None,*critical[0]],[None,*critical[1]]):
    ids = [x for x in p if x is not None]
    if len(ids)>=3 and all(T[i]&T[j] for i,j in combinations(ids,2)):
        print(len(ids),ids)
```
