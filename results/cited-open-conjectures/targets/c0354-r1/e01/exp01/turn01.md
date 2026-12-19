```python
from itertools import product
from math import comb
import numpy as np

def T(m, h):
    return sum(comb(m, j) for j in range(h, m + 1))

def D(m, t):
    d = m - (m - t) % 2
    return (1 << (m - d)) * T(d, (d + t) // 2)

splits = {m: D(m, 2) * D(27 - m, 2) for m in range(2, 26)}
P = max(splits.values())

# Trace masks 0,...,7 use bits 1,2,4 for the three labeled coordinates.
pairs = [(s, t) for s in range(8) for t in range(s, 8)]
ones = [(s, t, (s & t).bit_count()) for s, t in pairs]
zeros = [(s, t, (7 ^ (s | t)).bit_count()) for s, t in pairs]

def common_min(h, checks):
    return min(k + max(0, h[s] + h[t] - 12) for s, t, k in checks)

def survivors(checks):
    return [h for h in product((6, 7, 8), repeat=8) if common_min(h, checks) >= 2]

A, B = survivors(ones), survivors(zeros)
tails = {h: T(12, h) for h in (6, 7, 8)}

def weights(tables):
    return np.array([[tails[h] for h in row] for row in tables], dtype=np.int64)

# Every dot product counts subsets of [27], so int64 arithmetic is exact.
sizes = weights(A) @ weights(B).T
best = int(sizes.max())
winners = [(A[i], B[j]) for i, j in np.argwhere(sizes == best)]
flat = (7,) * 8
canonical = set()
for u in (3, 5, 6):
    canonical.add((tuple(8 - (s & u).bit_count() for s in range(8)), flat))
    canonical.add((flat, tuple(8 - ((7 ^ s) & u).bit_count() for s in range(8))))

a, b = min(winners)
print("product P, maximizing first-block sizes:", P, [m for m in splits if splits[m] == P])
print("tables tested per side, feasible on each side, feasible pairs:", 3**8, len(A), len(B), sizes.size)
print("maximum, gain over P, number of maximizers:", best, best - P, len(winners))
print("maximizers exactly the six canonical products:", set(winners) == canonical)
print("maximizing a, b in mask order:", a, b)
print("minimum common ones, minimum common zeros:", common_min(a, ones), common_min(b, zeros))
print("tails, per-trace cardinalities:", tails, [tails[x] * tails[y] for x, y in zip(a, b)])
both_relax = sizes[np.ix_([i for i, h in enumerate(A) if 6 in h],
                         [j for j, h in enumerate(B) if 6 in h])]
print("best when both sides use threshold 6, deficit from P:", int(both_relax.max()), P - int(both_relax.max()))
```
