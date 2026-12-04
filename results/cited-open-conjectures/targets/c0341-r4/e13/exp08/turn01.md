```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import numpy as np

# First test the common square-seam point (x,y)=(0,0). The two
# alternating hub sets A,B have six colors each, plus one spare color.
n = 15
full = (1 << n) - 1
def rot(m):
    return ((m << 1) & full) | (m >> 14)
def bits(m):
    return [i for i in range(n) if m >> i & 1]
stable = [m for m in range(1 << n) if not m & rot(m)]
def gaps(m):  # bit i means neither endpoint of edge (i,i+1) uses this color
    return full ^ (m | ((m >> 1) | ((m & 1) << 14)))
maxmask = {gaps(m): m for m in stable if m.bit_count() == 7}
sixmask = {gaps(m): m for m in stable if m.bit_count() == 6}
assert len(maxmask) == 15 and len(sixmask) == 140

# Assemble six actual stable masks with prescribed edge gaps. A total
# of 6 gaps means six size-7 masks; 8 means five size-7 and one size-6.
group = {}
for size in (6, 8):
    for c in combinations(range(n), size):
        g = sum(1 << i for i in c)
        rest = g
        masks = []
        if size == 8:
            h = next((h for h in sixmask if h & g == h), None)
            if h is None:
                continue
            masks.append(sixmask[h])
            rest ^= h
        masks += [maxmask[1 << i] for i in bits(rest)]
        assert len(masks) == 6
        group[g] = [sum(m >> i & 1 for m in masks) for i in range(n)]

# At an edge, at most one spare occurrence is possible. Its presence
# means exactly one of A or B has a gap there; otherwise neither does.
rows = []
for t in stable:
    if t.bit_count() not in (6, 7):
        continue
    touch = full ^ gaps(t)
    for sz in ((6,) if t.bit_count() == 6 else (6, 8)):
        for c in combinations(bits(touch), sz):
            a = sum(1 << i for i in c)
            b = touch ^ a
            if a in group and b in group:
                rows.append((a, b, t))
G = np.zeros((1 << n, n), dtype=np.int8)
for g, counts in group.items():
    G[g] = counts
rows = np.array(rows, dtype=np.int32)
A, B = G[rows[:,0]], G[rows[:,1]]
assert np.all(A + B + ((rows[:,2,None] >> np.arange(n)) & 1) == 6)

# Cheaper comparison: homomorphisms to C13 with opposite hubs equal.
pal = [sum(1 << ((6*j+i) % 13) for i in range(6)) for j in range(13)]
small = []
for s in (-1, 1):
    for back in range(n):
        for off in range(13):
            j = off
            rim = []
            for i in range(n):
                rim.append(pal[j])
                j = (j + (-s if i == back else s)) % 13
            assert j == off
            small.append([[ (m & pal[h]).bit_count() for m in rim] for h in (0,1)])
small = np.array(small, dtype=np.int8)
pos = [(h % 2, i % n) for h,(start,L) in enumerate(((0,3),(3,4),(7,4),(11,4)))
       for i in range(start,start+L+1)]
assert len(pos) == 19
def tables(P,Q):
    def pack(v):
        return int.from_bytes(np.packbits(v, bitorder="little").tobytes(),"little")
    return [[0]+[pack((6-d <= z) & (z <= 7-d)) for d in range(1,8)]
            for h,i in pos for z in [(P,Q)[h][:,i]]]
S = tables(small[:,0],small[:,1])
T = tables(A,B)
C = Counter()
examples = []
def search(seq, sm, big):
    p = len(seq)
    if p == 19:
        if seq[-1]+seq[0] not in (7,8):
            return
        C["profiles"] += 1
        if sm:
            C["C13_fold"] += 1
        elif big:
            C["extra_KG_fold"] += 1
        else:
            C["fold_fails"] += 1
            if len(examples) < 12:
                examples.append(tuple(2*d for d in seq))
        return
    opts = range(1,8) if not seq else (7-seq[-1],8-seq[-1])
    for d in opts:
        if 1 <= d <= 7 and (p != 18 or d+seq[0] in (7,8)):
            search(seq+(d,), sm & S[p][d], big & T[p][d])
search((), (1 << len(small))-1, (1 << len(rows))-1)
print("square exact common seam (0,0); labeled cyclic profiles, no symmetry reduction")
print("concrete rim laws:", len(small), "C13,", len(rows), "six A + six B + spare")
print(dict(C))
print("first uncovered even-length words (split 4|5|5|5):",examples)
```
