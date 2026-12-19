```python
from itertools import product
from collections import Counter
import numpy as np

r = 7
p = 3 ** np.arange(r, dtype=np.int64)
Y = (np.arange(3**r)[:, None] // p % 3).astype(np.int16)
ys = Y.sum(axis=1)
ones = (Y == 1).sum(axis=1)
I = np.eye(r, dtype=np.int16)
signs = ((1, 1), (1, -1), (-1, 1), (-1, -1))
row = np.array([[(Y[:, i] + a*Y[:, (i-1)%r] + b*Y[:, (i-2)%r]) % 3
                 for a, b in signs] for i in range(r)])

def matrix(w):
    M = I.copy()
    for i, j in enumerate(w):
        M[i, (i-1)%r], M[i, (i-2)%r] = signs[j]
    return M

def indexed_dp(M):
    F = np.zeros((16, 3**r), dtype=np.int64)
    F[0, 0] = 1
    for g in np.vstack((I, -M.T)):
        prev = ((Y-g) % 3) @ p
        for _ in range(2):
            F[1:] = F[1:] + F[:-1][:, prev]
    return F

stats = Counter()
hist = Counter()
survivors = []
best = None
for w in product(range(4), repeat=r):
    if len(set(w)) == 1 or any(w[i:]+w[:i] < w for i in range(1, r)):
        continue
    orbit = r  # r is prime and w is nonconstant
    stats["all"] += orbit
    X = row[np.arange(r), w]
    if np.any(~X[:, 1:].any(axis=0)):  # a nonzero y maps to zero
        stats["singular"] += orbit
        continue
    stats["invertible"] += orbit
    mask = (X.sum(axis=0) + ys == 15)
    c = int(np.left_shift(1, ones[mask] + (X[:, mask] == 1).sum(axis=0)).sum())
    hist[c] += orbit
    if best is None or c < best[0]:
        best = (c, w)
    if c == 0:
        F = indexed_dp(matrix(w))
        assert F[15, 0] == 0
        holes = np.flatnonzero(F[14] == 0)
        survivors.append((w, len(holes), None if not len(holes) else Y[holes[0]].tolist()))
        stats["core_misses_15"] += orbit
        if len(holes):
            stats["has_final_term"] += orbit

c, w = best
F = indexed_dp(matrix(w))
assert int(F[15, 0]) == c
print("Band signs by digit:", signs)
print("Labelled totals:", dict(stats))
print("C15(0): min, max, distinct values:", min(hist), max(hist), len(hist))
print("Five lowest (indexed count, labelled frequency):", sorted(hist.items())[:5])
print("Minimum example: row digits, C15(0), min_h C14(h):", w, c, int(F[14].min()))
print("Zero-core rotation representatives (word, hole count, first h):", survivors[:20],
      "total:", len(survivors))
```
