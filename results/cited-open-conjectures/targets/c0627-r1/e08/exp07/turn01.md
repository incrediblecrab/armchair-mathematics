```python
import itertools as it
import math
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

A = [(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)]
G = [a+b for a in A for b in A]
packed = np.array([sum(x << (5*j) for j,x in enumerate(g)) for g in G], dtype=np.int64)
perms = [(0,)+p+(4,) for p in it.permutations((1,2,3))]
actions = np.array([[5*(c[j] if tr else r[i]) + (r[i] if tr else c[j])
                     for i in range(5) for j in range(5)]
                    for r in perms for c in perms for tr in (0,1)])
lut = []
for start, width in [(0,8),(8,8),(16,9)]:
    table = np.zeros((1 << width, len(actions)), np.int32)
    for m in range(1,1 << width):
        b = m & -m
        table[m] = table[m-b] | (1 << actions[:,start+b.bit_length()-1])
    lut.append(table)

seen = np.zeros(1 << 25, dtype=bool)
low = [[m for m in range(4096) if m.bit_count()==k] for k in range(12)]
groups = defaultdict(list)
for hi in range(8192):
    k = 11-hi.bit_count()
    if not 0 <= k <= 11:
        continue
    for lo in low[k]:
        h = (hi << 12) | lo
        if seen[h]:
            continue
        orb = np.unique(lut[0][h&255] | lut[1][(h>>8)&255] | lut[2][h>>16])
        seen[orb] = True
        cells = tuple(i for i in range(25) if (h>>i)&1)
        groups[cells[5:]].append((cells[:5],len(orb)))
assert seen.sum() == math.comb(25,11)
del seen

# A half-profile key consists of an exact length and six base-four residues.
# Store complementary keys for the six-cell half; equal keys give exactly
# the requested 24 terms and six zero residues.
digits = {}
lengths = {}
for n in (5,6):
    d = np.array(list(it.product(range(4),repeat=n)),dtype=np.int64)
    s = d.sum(axis=1)
    keep = (s >= 24-3*(11-n))
    digits[n], lengths[n] = d[keep], s[keep]
lane20 = sum(20 << (5*j) for j in range(6))
def keys(cells):
    n = len(cells)
    z = digits[n] @ packed[list(cells)]
    t = lengths[n]
    if n==6:
        t, z = 24-t, lane20-z
    key = t << 12
    for j in range(6):
        key |= ((z >> (5*j)) & 3) << (2*j)
    return key.astype(np.int32)
leftkeys = lru_cache(None)(keys)
lookup = np.zeros(16*4096,np.int32)
hist = Counter()
misses = []
example = None
for right, entries in groups.items():
    rk = keys(right)
    ids, counts = np.unique(rk,return_counts=True)
    lookup[ids] = counts
    for left, weight in entries:
        lk = leftkeys(left)
        count = int(lookup[lk].sum())
        hist[count] += weight
        if not count:
            misses.append((sum(1<<i for i in left+right),weight))
        elif example is None:
            i = int(np.flatnonzero(lookup[lk])[0])
            j = int(np.flatnonzero(rk==lk[i])[0])
            y = np.r_[digits[5][i],digits[6][j]]
            cells = left+right
            sums = y @ np.array([G[c] for c in cells])
            assert y.sum()==24 and np.all(sums%4==0)
            example = (cells,y.tolist(),sums.tolist(),count)
    lookup[ids] = 0

assert sum(hist.values()) == math.comb(25,11)
print("heavy supports; orbit representatives:", sum(hist.values()), sum(map(len,groups.values())))
print("F24 misses, labeled and representatives:", hist[0], len(misses))
print("quadrupled-profile count min/max, labeled histogram below 6:",
      min(hist),max(hist),[(k,hist[k]) for k in range(6)])
print("example (row-major cells, Y, integer sums of Yg, number of profiles):",example)
print("first miss masks and orbit sizes:",misses[:16])
print("light completions per H:",math.comb(14,7))
if misses:
    import tempfile, os
    fd, path = tempfile.mkstemp(prefix="egz_grid16_H_",suffix=".npy")
    with os.fdopen(fd,"wb") as f:
        np.save(f,np.array(misses,dtype=np.int32))
    print("surviving representatives file:",path)
```
