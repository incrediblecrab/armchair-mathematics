```python
import itertools
from functools import lru_cache

import numpy as np

# Remaining class (6,6,6): the two pairs occupy columns (7,8) and (9,10)
# in EVERY row, independently of orientation. Count fair six-item prefixes
# exactly. Every fair prefix has at least 3*3 distinct safe extensions:
# give both items of each pair to the same recipient.
small = (-2, -1, 1, 2)

def fair(row, mask, t):
    vals = row[:t]
    owned = sum(v for j, v in enumerate(vals) if mask & (1 << j))
    repair = max([0] + [-v if mask & (1 << j) else v
                        for j, v in enumerate(vals)])
    return 3 * (owned + repair) >= sum(vals)

@lru_cache(None)
def profile(row):
    if not row:
        return 1
    t = len(row)
    prev = profile(row[:-1])
    eligible = prev | (prev << (1 << (t-1)))
    return sum(1 << mask for mask in range(1 << t)
               if eligible & (1 << mask) and fair(row, mask, t))

for t in range(1, 7):
    reps = {}
    for row in itertools.product(small, repeat=t):
        reps.setdefault(profile(row), row)
    minimal = []
    for p in sorted(reps, key=lambda x: (x.bit_count(), x)):
        if not any((s & p) == s for s in minimal):
            minimal.append(p)
    n = len(minimal)
    K = 1 << t
    E = np.array([[(p >> b) & 1 for b in range(K)] for p in minimal],
                 dtype=np.int16)
    masks = np.arange(K)
    b, c = masks[:, None], masks[None, :]
    disjoint = (b & c) == 0
    a = (K-1) ^ b ^ c
    best, arg = 3**t + 1, None
    for i in range(n):
        # For row i of agent 1, pairs (b,c) are the other two ownership
        # masks; disjoint b,c uniquely determine a. Entry (j,k) of S is
        # the exact number of recipient maps for the corresponding triple.
        # All products and partial sums are <= 3^6 = 729.
        W = (disjoint & (E[i, a] != 0)).astype(np.int16)
        rest = E[i:]
        S = (rest @ W) @ rest.T
        idx = int(S.argmin())
        z = int(S.flat[idx])
        if z < best:
            j, k = np.unravel_index(idx, S.shape)
            best, arg = z, (i, i+int(j), i+int(k))
    print("small-prefix length", t, "minimal profiles", n,
          "unordered minimal triples", n*(n+1)*(n+2)//6,
          "exact minimum surviving maps", best, flush=True)

prefix_rows = tuple(reps[minimal[i]] for i in arg)
print("six-item minimum attained by", prefix_rows, flush=True)

def masks_for(history):
    return tuple(sum(1 << j for j, x in enumerate(history) if x == i)
                 for i in range(3))

first6 = [(hist, ms) for hist in itertools.product(range(3), repeat=6)
          if all(all(fair(r, mask, t) for t in range(1, 7))
                 for r, mask in zip(prefix_rows, ms := masks_for(hist)))] if False else []
for hist in itertools.product(range(3), repeat=6):
    ms = masks_for(hist)
    if all(all(fair(r, mask, t) for t in range(1, 7))
           for r, mask in zip(prefix_rows, ms)):
        first6.append((hist, ms))
assert len(first6) == best
print("universal lower bound for (6,6,6)", 9*best, flush=True)

# Check the nine extensions per fair prefix, and count ALL fair histories
# for each of the 64 orientations on this minimizing six-item triple.
orient = list(itertools.product((-1, 1), repeat=2))
suffixes = list(itertools.product(range(3), repeat=4))
suffix_masks = [tuple(x << 6 for x in masks_for(s)) for s in suffixes]
same = [s[0] == s[1] and s[2] == s[3] for s in suffixes]
@lru_cache(None)
def tail_ok(row):
    return tuple(all(fair(row, mask, t) for t in range(7, 11))
                 for mask in range(1024))

totals = []
for orientation in itertools.product(orient, repeat=3):
    U = tuple(r + (32*x, -32*x, 1024*y, -1024*y)
              for r, (x, y) in zip(prefix_rows, orientation))
    flags = list(map(tail_ok, U))
    count = 0
    for _, ms in first6:
        for forced_safe, tail in zip(same, suffix_masks):
            survives = all(flags[i][ms[i] | tail[i]] for i in range(3))
            assert not forced_safe or survives
            count += survives
    totals.append(count)
print("all fair maps for the 64 orientations of the minimizing prefix:",
      "min", min(totals), "max", max(totals), flush=True)
```
