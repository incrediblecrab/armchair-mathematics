```python
from itertools import product
from random import Random
from fractions import Fraction
from hashlib import sha256
import numpy as np

signs = (1, 1, -1, 1, -1, -1, 1, 1)
grid = list(product(range(1, 7), repeat=4))

def matrix(seed):
    rng = Random(int(seed))
    return np.array([[s * rng.choice((1, 2, 4, 5)) for s in signs]
                     for _ in range(4)], dtype=np.int16)

# Enumerate all 4^8 recipient maps. Each row independently tests all
# 256 possible owned subsets directly against the prefix definition.
ids = np.arange(4**8, dtype=np.int32)
owners = (ids[:, None] // (4 ** np.arange(7, -1, -1))) % 4
powers = 1 << np.arange(8)
owned_masks = np.array([(owners == i) @ powers for i in range(4)])
bits = ((np.arange(256)[:, None] & powers) != 0)

def frontier(M):
    fair = np.ones(len(ids), dtype=bool)
    cols = [None] * 8
    for i, v in enumerate(M):
        passes = np.ones(256, dtype=bool)
        for t in range(1, 9):
            x, w = bits[:, :t], v[:t]
            d = w.sum() - 4 * (x*w).sum(axis=1)
            r = np.maximum(0, np.where(x, -w, w).max(axis=1))
            passes &= d <= 4*r
        h = owned_masks[i]
        fair &= passes[h]
        cols[i], cols[i+4] = d[h], r[h]
    states, first = np.unique(np.column_stack(cols)[fair].astype(np.int16),
                              axis=0, return_index=True)
    return states[:, :4], states[:, 4:], ids[fair][first], int(fair.sum())

def grid_counts(D, R):
    halves = []
    for j in (1, 2, 3):
        b = np.arange(1, 7, dtype=np.int16)[:, None]
        cap = [(4*np.maximum(R[:, i], b) - D[:, i] + j*b) // (4*b)
               for i in range(4)]
        halves.append([(cap[i][:, None, :] + cap[i+1][None, :, :]).reshape(36, -1)
                       for i in (0, 2)])
    C = np.empty((1296, 3), dtype=np.int32)
    for p in range(36):
        live = np.ones((36, len(D)), dtype=bool)
        for j, (left, right) in enumerate(halves, start=1):
            live &= left[p] + right >= j
            C[p*36:p*36+36, j-1] = live.sum(axis=1)
    return C

all_counts, summary = [], []
for s in range(32):
    D, R, representatives, nh = frontier(matrix(s))
    safe = ((D <= 0).sum(axis=1) >= 3)
    # A distinct recipient for copy j works for every positive cost
    # if D_i <= j R_i. These three row-eligibility sets are nested.
    nested = np.logical_and.reduce([((D <= j*R).sum(axis=1) >= j)
                                    for j in (1, 2, 3)])
    assert np.all(~safe | nested)
    C = grid_counts(D, R)
    assert np.all(C[:, 2] >= nested.sum())
    summary.append((nh, len(D), int(safe.sum()), int(nested.sum())))
    all_counts.append(C)

C = np.stack(all_counts)
S = np.array(summary)
assert S.sum(axis=0)[:3].tolist() == [827419, 288674, 75485]
assert C.sum(axis=(0, 1)).tolist() == [374112959, 374101147, 374082825]
assert np.all(C[:, :, 2] > 0)
ratio, s, h = min((Fraction(int(c3), int(c2)), s, h)
                  for s, table in enumerate(C)
                  for h, (_, c2, c3) in enumerate(table) if c2 > 0)
b = np.array(grid[h], dtype=np.int16)
D, R, representatives, _ = frontier(matrix(s))

# Cross-check the least-surviving pair by directly trying all 64 suffix
# maps, allowing the new repair only for agents actually owning a copy.
covered = np.zeros((3, len(D)), dtype=bool)
for suffix in product(range(4), repeat=3):
    q = np.zeros(4, dtype=np.int16)
    live = np.ones(len(D), dtype=bool)
    for j, o in enumerate(suffix, start=1):
        q[o] += 1
        new_d = D + (4*q-j)*b
        new_r = np.maximum(R, np.where(q > 0, b, 0))
        live &= (new_d <= 4*new_r).all(axis=1)
        covered[j-1] |= live

direct = covered.sum(axis=1).tolist()
assert direct == C[s, h].tolist()
w = int(np.flatnonzero((D <= 0).sum(axis=1) >= 3)[0])
three = np.flatnonzero(D[w] <= 0)[:3].tolist()
cycle = three + [i for i in range(4) if i not in three]

print("Totals/min/max: fair maps, distinct states, simple witnesses, nested witnesses")
print(S.sum(axis=0).tolist(), S.min(axis=0).tolist(), S.max(axis=0).tolist())
print("Seed/vector pairs with a survivor at 1,2,3:", (C>0).sum(axis=(0,1)).tolist())
print("Pairs losing states from 1 to 2, from 2 to 3:",
      int((C[:,:,1]<C[:,:,0]).sum()), int((C[:,:,2]<C[:,:,1]).sum()))
print("Worst third/second fraction", str(ratio), "seed", s, "b", grid[h],
      "direct distinct-state counts", direct, "fair states before suffix", len(D))
print("Matrix", matrix(s).tolist())
print("Cost-independent witness for that seed: prefix recipients (1-based)",
      (owners[representatives[w]] + 1).tolist(), "D", D[w].tolist(), "R", R[w].tolist(),
      "then repeat cycle", [i+1 for i in cycle])
print("Counts SHA256 [seed, lexicographic b, j], little-endian int32:",
      sha256(C.astype("<i4").tobytes()).hexdigest())
```
