```python
from itertools import product
from random import Random
from functools import reduce
from operator import or_
from fractions import Fraction
from hashlib import sha256
import numpy as np

signs = (1, 1, -1, 1, -1, -1, 1, 1)
costs = range(1, 7)
grid = list(product(costs, repeat=4))

def matrix(seed):
    rng = Random(seed)
    return np.array([[s * rng.choice((1, 2, 4, 5)) for s in signs]
                     for _ in range(4)], dtype=np.int16)

def frontier(M):
    D = np.zeros((1, 4), dtype=np.int16)
    R = np.zeros_like(D)
    for col in M.T:
        ds, rs = [], []
        for owner in range(4):
            delta, repair = col.copy(), col.copy()
            delta[owner] = -3 * col[owner]
            repair[owner] = -col[owner]
            d, r = D + delta, np.maximum(R, repair)
            fair = (d <= 4 * r).all(axis=1)
            ds.append(d[fair])
            rs.append(r[fair])
        D, R = np.concatenate(ds), np.concatenate(rs)
    F = np.unique(np.column_stack((D, R)), axis=0)
    return len(D), F[:, :4], F[:, 4:]

def bits(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")

def counts(D, R):
    # These states can give the three chores to distinct nondeficit agents.
    safe = ((D <= 0).sum(axis=1) >= 3)
    guaranteed = int(safe.sum())
    D, R = D[~safe], R[~safe]
    full = (1 << len(D)) - 1
    pairs = {}
    for j in (1, 2, 3):
        slots = {}
        for i, b in product(range(4), costs):
            limit = 4 * np.maximum(R[:, i], b) - D[:, i] + j*b
            slots[i, b] = [full] + [bits(limit >= 4*b*q) for q in range(1, j+1)]
        for i, b, c in product((0, 2), costs, costs):
            x, y = slots[i, b], slots[i+1, c]
            pairs[j, i, b, c] = [
                reduce(or_, (x[h] & y[q-h] for h in range(q+1)))
                for q in range(j+1)
            ]
    out = []
    for a, b, c, d in grid:
        live, row = full, []
        for j in (1, 2, 3):
            x, y = pairs[j, 0, a, b], pairs[j, 2, c, d]
            live &= reduce(or_, (x[h] & y[j-h] for h in range(j+1)))
            row.append(guaranteed + live.bit_count())
        out.append(row)
    return guaranteed, out

all_counts, summary = [], []
for seed in range(32):
    histories, D, R = frontier(matrix(seed))
    guaranteed, out = counts(D, R)
    all_counts.append(out)
    summary.append((histories, len(D), guaranteed))

C = np.array(all_counts, dtype=np.int32)
S = np.array(summary, dtype=np.int64)
assert (C[:, :, 0] <= S[:, 1, None]).all()
assert (C[:, :, 0] >= C[:, :, 1]).all() and (C[:, :, 1] >= C[:, :, 2]).all()
print("Seeds 0..31, row-major Random(seed).choice; b in lexicographic order.")
print("Fair histories / distinct fair states / states with >=3 nonpositive deficits:",
      "totals", S.sum(axis=0).tolist(), "min", S.min(axis=0).tolist(),
      "max", S.max(axis=0).tolist())
print("Seeds admitting the universal three-recipient witness:", int((S[:, 2] > 0).sum()))
print("Prefix/cost-vector pairs:", len(grid)*32,
      "extendible after j=1,2,3:", (C > 0).sum(axis=(0, 1)).tolist())
print("Extendible distinct-state counts over pairs:",
      "sum", C.sum(axis=(0, 1)).tolist(), "min", C.min(axis=(0, 1)).tolist(),
      "max", C.max(axis=(0, 1)).tolist())
print("Pairs losing at least one state on copy three:", int((C[:,:,2] < C[:,:,1]).sum()))
if (C[:,:,1] > 0).any():
    ratio, s, h = min((Fraction(int(C[s,h,2]), int(C[s,h,1])), s, h)
                      for s, h in zip(*np.nonzero(C[:,:,1] > 0)))
    print("Smallest third/second survival fraction:", str(ratio),
          "seed", s, "b", grid[h], "counts", C[s,h].tolist(),
          "seed summary", summary[s], "matrix", matrix(s).tolist())
print("SHA256 of counts [seed,b,j], little-endian int32:", sha256(C.astype("<i4").tobytes()).hexdigest())
hits = np.argwhere(C[:,:,2] == 0)
print("Zero-three pairs:", len(hits), "positive-two/zero-three pairs:",
      int(((C[:,:,1] > 0) & (C[:,:,2] == 0)).sum()))
if len(hits):
    s, h = map(int, hits[0])
    print("CHECK CANDIDATE: prefix", matrix(s).tolist(), "append column",
          [-b for b in grid[h]], "three times; counts", C[s,h].tolist())
```
