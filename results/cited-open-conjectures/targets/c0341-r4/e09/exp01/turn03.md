```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
import numpy as np

# Direct positive certificates: enumerate actual 11-color palettes, without
# using the dual inequalities or assuming that feasible overlaps form intervals.
def selections(n):
    return np.array([np.bincount(s, minlength=n)
                     for s in combinations_with_replacement(range(n), 5)],
                    dtype=np.int16)

pick3, pick4 = selections(4), selections(8)
fourth_overlaps = pick4 @ np.array([[(m >> i) & 1 for i in range(3)]
                                    for m in range(8)], dtype=np.int16)
# Axis order: 01, 02, 03, 12, 13, 23.
four = np.zeros((6,) * 6, dtype=bool)
for z01 in range(6):
    sizes = np.array([1 + z01, 5 - z01, 5 - z01, z01])
    for third in pick3[np.all(pick3 <= sizes, axis=1)]:
        sizes3 = np.r_[sizes - third, third]
        z03, z13, z23 = fourth_overlaps[np.all(pick4 <= sizes3, axis=1)].T
        four[z01, third[1] + third[3], z03,
             third[2] + third[3], z13, z23] = True
three = four.any(axis=(2, 4, 5))  # 01, 02, 12
print("realizable six-overlap vectors on one 11-color palette:", int(four.sum()))

def indices(mask):
    return [i for i in range(6) if mask >> i & 1]

def project(table, axis, masks):
    a = np.moveaxis(table, axis, 0)
    return np.moveaxis(np.stack([a[indices(m)].any(axis=0) for m in masks]), 0, axis)

lengths = range(1, 12)
path = [sum(1 << z for z in range(6)
            if (z <= d//2 if d % 2 else 5-z <= d//2)) for d in lengths]
diamond = four
for axis in range(1, 6):
    diamond = project(diamond, axis, path)
diamond = sum((1 << z) * diamond[z].astype(np.uint8) for z in range(6))

D = Counter()
for edges in product(lengths, repeat=5):
    a,b,c,d,e = edges  # 02,03,12,13,23
    if any(s % 2 and s < 13 for s in (a+b+e, c+d+e, a+b+c+d)):
        continue
    routes = (a+c, b+d, a+e+d, b+e+c)
    even, odd = (min([13] + [s for s in routes if s % 2 == i]) for i in (0,1))
    D[even, odd, int(diamond[tuple(s-1 for s in edges)])] += 1

@cache
def glue(m, n):
    return sum(1 << y for y in range(6)
               if any(three[x,y,z] for x in indices(m) for z in indices(n)))

def series(A, B):
    out = Counter()
    for (e,o,m), u in A.items():
        for (f,p,n), v in B.items():
            out[min(13,e+f,o+p), min(13,e+p,o+f), glue(m,n)] += u*v
    return out

P = Counter({(13 if d%2 else d, d if d%2 else 13, path[d-1]): 1 for d in lengths})
DD = series(D,D)
C = series(DD,P)
assert C.total() == 11 * D.total()**2
keys = sorted(C)
print("integral diamond, double-diamond, cap signatures:", len(D), len(DD), len(C))
print("cap signatures (even distance, odd distance, feasible integer overlaps):",
      [(e,o,indices(m)) for e,o,m in keys])

seam = four
for axis in range(6):
    seam = project(seam, axis, [m for e,o,m in keys] if axis in (1,4) else path)
seam = seam.transpose(0,3,5,2,1,4)  # cyclic rim, then diagonals 02 and 13

E,O = np.array([s[:2] for s in keys], dtype=np.int16).T
both = (np.minimum(E[:,None]+E, O[:,None]+O), np.minimum(E[:,None]+O, O[:,None]+E))
def safe(s, profile):
    return s + profile[1-(s%2)] >= 13

freq = np.zeros((len(keys),len(keys)), dtype=np.int32)
badfreq = np.zeros_like(freq)
first = None
for rim in product(lengths, repeat=4):
    a,b,c,d = rim
    if sum(rim)%2 and sum(rim)<13:
        continue
    legal = ((safe(a+b,(E,O)) & safe(c+d,(E,O)))[:,None] &
             (safe(b+c,(E,O)) & safe(d+a,(E,O)))[None,:] &
             safe(a+c,both) & safe(b+d,both))
    bad = legal & ~seam[tuple(s-1 for s in rim)]
    freq += legal
    badfreq += bad
    if first is None and bad.any():
        i,j = np.argwhere(bad)[0]
        first = (rim, keys[i], keys[j])

def weighted(f):
    return sum(int(f[i,j])*C[x]*C[y] for i,x in enumerate(keys) for j,y in enumerate(keys))

print("labeled legal signature tests / without a direct palette:", int(freq.sum()), int(badfreq.sum()))
print("labeled legal 26-chain vectors / without a direct palette:", weighted(freq), weighted(badfreq))
print("first signature lacking a direct palette:", first)
```
