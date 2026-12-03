```python
from collections import defaultdict
from math import comb, prod
import numpy as np
import random

A = [(0,0,0), (0,1,1), (1,0,1), (1,1,0), (1,1,1)]
G = [a+b for a in A for b in A]
rng = random.Random(160606)
ways = {h: comb(25,18)*comb(18,h)*comb(18,33-2*h) for h in range(8,17)}
print("Labeled placements by h:", ways)
print("h=9..12 total:", sum(ways[h] for h in range(9,13)))
print("h=8..16 total:", sum(ways.values()))
print("starting histogram:", comb(25,12)*comb(12,3)*comb(13,6))

# Independent direct count on one 12-cell core. Enumerate all half-counts
# 0 <= Y_i <= floor(M_i/2), without margin tests or digit restrictions.
def keys(cells, caps, complement):
    v = np.zeros(1, dtype=np.int64)
    for i, cap in zip(cells, caps):
        column = (1 << 36) + sum(b << (6*j) for j,b in enumerate(G[i]))
        v = (v[:,None] + np.arange(cap//2+1, dtype=np.int64)*column).ravel()
    length = v >> 36
    key = ((48-length) if complement else length) << 18
    for j in range(6):
        s = (v >> (6*j)) & 7
        key |= ((-s if complement else s) & 7) << (3*j)
    return key

def halves(cells, caps):
    return keys(cells[:6], caps[:6], False), keys(cells[6:], caps[6:], True)

def overlap(left, right):
    lu, lc = np.unique(left, return_counts=True)
    ru, rc = np.unique(right, return_counts=True)
    common, ia, ib = np.intersect1d(lu, ru, assume_unique=True, return_indices=True)
    return int(lc[ia] @ rc[ib]), common

best = None
for _ in range(40):
    cells = sorted(rng.sample(range(25), 12))
    if overlap(*halves(cells, [11]*12))[0]:
        continue
    low = set(rng.sample(cells, 3))
    caps = [11 if i in low else 15 for i in cells]
    n, _ = overlap(*halves(cells, caps))
    assert n > 0
    if best is None or n < best[0]:
        best = n, cells, caps
    if n == 1:
        break
assert best is not None
n, cells, caps = best
left, right = halves(cells, caps)
_, common = overlap(left, right)

def weighted_half(keys_, caps_):
    weights, first = defaultdict(int), {}
    for idx in np.flatnonzero(np.isin(keys_, common)):
        k, d = int(keys_[idx]), int(idx)
        x = []
        for cap in reversed(caps_):
            d, y = divmod(d, cap//2+1)
            x.append(2*y)
        x.reverse()
        weights[k] += prod(comb(m,t) for m,t in zip(caps_,x))
        first.setdefault(k,x)
    return weights, first

lw, lx = weighted_half(left,caps[:6])
rw, rx = weighted_half(right,caps[6:])
indexed = sum(lw[k]*rw[k] for k in lw)
k = int(common[0])
x = lx[k]+rx[k]
sums = tuple(sum(t*G[i][j] for i,t in zip(cells,x)) for j in range(6))
assert sum(x)==96 and all(t%16==0 for t in sums)
lights = sorted(set(range(25))-set(cells))[:6]
M, X = [0]*25, [0]*25
for i,m,t in zip(cells,caps,x):
    M[i],X[i] = m,t
for i in lights:
    M[i] = 3
assert sum(M)==186 and all(0<=t<=m and t%2==0 for m,t in zip(M,X))
print("Explicit example, row-major in A order:")
for i in range(0,25,5):
    print("M", M[i:i+5], " X", X[i:i+5])
print("All-11 heavy-only baseline: 0 even profiles")
print("Actual heavy-only even profiles:", n, "exact indexed contribution:", indexed)
print("Displayed profile coordinate sums:", sums, "indexed weight:",
      prod(comb(m,t) for m,t in zip(M,X)))
```
