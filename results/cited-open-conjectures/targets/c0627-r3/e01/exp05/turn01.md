```python
import itertools as it
import math
from collections import Counter
from functools import lru_cache

import numpy as np

# Cell (i,j) represents (a_i, f_j + (q/2)*v_ij), with
# a=(0,e1,e2), f=(0,e1,e2,e3), and arbitrary three-bit shifts v_ij.
# First search: ALL shifts and ALL multiplicities strictly below q at q=4,8.
def compositions(n, k):
    for bars in it.combinations(range(n + k - 1), k - 1):
        stops = (-1,) + bars + (n + k - 1,)
        yield tuple(b - a - 1 for a, b in zip(stops, stops[1:]))

row_perms = list(it.permutations(range(3)))
row_sets = np.array([[s >> i & 1 for i in range(3)] for s in range(1, 7)])
patterns = []
for t in range(64):
    p = np.zeros((3, 4), dtype=int)
    for i, j in it.product(range(2), range(1, 4)):
        p[i, j] = t >> (3*i + j-1) & 1
    p[:2, 0] = p[:2, 1:].sum(axis=1) % 2
    p[2] = p[:2].sum(axis=0) % 2
    patterns.append(p)
order = sorted(range(64), key=lambda t: (patterns[t].sum(), t))

@lru_cache(None)
def plans(q, t):
    p = patterns[t]
    r = np.array(list(compositions(5, 3))) * q
    c = np.array(list(compositions(10, 4))) * (q//2)
    r = r[(r <= 4*(q-1)).all(axis=1)]
    c = c[(c <= 3*(q-1)).all(axis=1)]
    if not t:
        c = c[(c % q == 0).all(axis=1)]
    r = (r - p.sum(axis=1)) // 2
    c = c[(c >= p.sum(axis=0)).all(axis=1)]
    w = (((c[:, 1:] // (q//2)) % 2) @ np.array([1, 2, 4]))
    c = (c - p.sum(axis=0)) // 2
    r = r[(r >= 0).all(axis=1)]
    return r, r @ row_sets.T, c, w

def attainable(q, m, t):
    # For each subset I of rows, its demand must be at most
    # sum_j min(column_demand_j, sum_{i in I} cap_ij).
    # These are all the integral transportation max-flow cuts.
    cap = (m - patterns[t]) // 2
    if cap.min() < 0:
        return 0
    r, rcuts, c, w = plans(q, t)
    okr = (r <= cap.sum(axis=1)).all(axis=1)
    okc = (c <= cap.sum(axis=0)).all(axis=1)
    if not okr.any() or not okc.any():
        return 0
    upper = np.minimum(c[okc, None, :], (row_sets @ cap)[None, :, :]).sum(axis=2)
    good = (upper[:, None, :] >= rcuts[None, okr, :]).all(axis=2).any(axis=1)
    return sum(1 << int(x) for x in set(w[okc][good]))

def classify(q, m):
    masks = []
    for t in order:
        mask = attainable(q, m, t)
        if not t and mask:
            return "even counts", None
        if mask == 255:
            return "one parity works for all shifts", None
        if t and mask:
            masks.append((t, mask))
    # Every shift table induces a linear map F2^6 -> F2^3 on parities;
    # every such map occurs by taking shifts only in the six free cells.
    ids = np.arange(8**6, dtype=np.uint32)
    for t, mask in sorted(masks, key=lambda a: -a[1].bit_count()):
        w = np.zeros_like(ids)
        for k in range(6):
            if t >> k & 1:
                w ^= (ids >> (3*k)) & 7
        ids = ids[((np.uint32(mask) >> w) & 1) == 0]
        if not ids.size:
            return "multiple parities cover all shifts", None
    return "candidate", (int(ids[0]), len(ids))

for q in (4, 8):
    deficit = 12*(q-1) - (10*q-5)
    stats, weighted = Counter(), Counter()
    for d in compositions(deficit, 12):
        if max(d) >= q:
            continue
        rows = (d[:4], d[4:8], d[8:])
        cols = tuple(zip(*rows))
        if cols != tuple(sorted(cols)):
            continue
        images = {tuple(sorted(tuple(col[i] for i in perm) for col in cols))
                  for perm in row_perms}
        if cols != min(images):
            continue
        weight = len(images)*24 // math.prod(math.factorial(n) for n in Counter(cols).values())
        m = q-1-np.array(rows)
        label, candidate = classify(q, m)
        stats[label] += 1
        weighted[label] += weight
        if candidate:
            u, n = candidate
            v = np.zeros((3, 4), dtype=int)
            for k in range(6):
                v[k//3, 1+k%3] = u >> (3*k) & 7
            print("CANDIDATE", q, "multiplicities", m.tolist(), "shift masks",
                  v.tolist(), "avoiding maps", n, flush=True)
            raise SystemExit
    expected = sum((-1)**i * math.comb(12, i) * math.comb(deficit-i*q+11, 11)
                   for i in range(deficit//q+1))
    assert sum(weighted.values()) == expected
    print("q", q, "orbit counts", dict(stats), "labelled tables", dict(weighted),
          "linear shift maps per table", 8**6, flush=True)
```
