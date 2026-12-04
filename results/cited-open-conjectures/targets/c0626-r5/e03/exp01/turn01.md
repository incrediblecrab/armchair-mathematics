```python
from itertools import product, permutations
from collections import defaultdict, Counter
from math import comb
import numpy as np

# Tags are 0,1,2,3 under XOR. Group fiber multiplicities by (a,M,sigma)
# for a>=5; use the actual multiplicities below 5.
nsig = []
for a in range(66):
    sig = set()
    for c0 in range(a+1):
        for c1 in range(a-c0+1):
            for c2 in range(a-c0-c1+1):
                c = (c0,c1,c2,a-c0-c1-c2)
                M = sum(1<<i for i in range(4) if c[i])
                s = (c[1]&1) ^ (2*(c[2]&1)) ^ (3*(c[3]&1))
                if (a == 64 and s == 0) or (a == 65 and M & (1<<s)):
                    continue
                sig.add((M,s) if a>=5 else c)
    nsig.append(len(sig))
print("64-free signature counts by size:", nsig)

# A label-independent first pass: 8*t terms with tag sum 0 can be
# chosen from any fiber of size >=8*t+2, for t=1,...,7.
# Generate all length-192 quotient profiles on this grid.
half = defaultdict(list)
for h in product(range(8),repeat=4):
    L = sum(h)
    if L%8 == 0:
        half[L,(h[1]+h[3])%8,(h[2]+h[3])%8].append(h)
profiles = [p+r for (L,y,z),hs in list(half.items()) for p in hs
            for r in half.get((24-L,-y%8,-z%8),())]
assert all(sum(p)==24 and all(sum(p[i] for i in range(8) if i>>b&1)%8==0
                               for b in range(3)) for p in profiles)
ok = np.zeros((8,)*8,dtype=bool)
if profiles:
    ok[tuple(np.array(profiles).T)] = True
for ax in range(8):
    np.maximum.accumulate(ok,axis=ax,out=ok)

# For given capacity indices i, each size is at most 8*i+9 (including i=7).
# Count only remaining boxes whose upper corner can reach 383.
tail = np.indices((8,)*6,dtype=np.int16).sum(axis=0)
hist = Counter()
examples = []
occ = Counter()
for i,j in product(range(8),repeat=2):
    possible = (8*(i+j+tail)+72 >= 383) & (~ok[i,j])
    vals,counts = np.unique((i+j+tail)[possible],return_counts=True)
    hist.update(dict(zip(map(int,vals),map(int,counts))))
    ids = np.argwhere(possible)
    for row in ids[:3]:
        examples.append((i,j,*map(int,row)))
    for k in range(6,9):
        # Potential occupancy k: subtract the upper sizes at the
        # 8-k cheapest vertices; empty vertices must have capacity 0.
        need = 8-k
        zeros = (np.indices((8,)*6,dtype=np.int8)==0).sum(axis=0)+(i==0)+(j==0)
        occ[k] += int(np.count_nonzero(possible & (zeros>=need) &
                                       (8*(i+j+tail)+72-9*need>=383)))
print("8-grid quotient profiles:",len(profiles))
print("uncovered ordered coarse boxes by sum of capacity indices:",sorted(hist.items()))
print("boxes compatible with occupancy 6,7,8:",sorted(occ.items()))
print("first uncovered examples:",examples[:10])
```
