```python
from functools import cache
from itertools import combinations, permutations, product
from math import gcd
import numpy as np

# Bits are indexed by position in the packet permutation; 1 means reversed.
specs = list(product(permutations(range(5)), product((0, 1), repeat=5)))

def longest_paths(orders, d):
    batch, n = orders.shape
    # right[i] and left[i] summarize paths starting at i whose first
    # step is right or left, respectively, over strictly smaller spans.
    right = np.ones((batch, n), dtype=np.uint8)
    left = right.copy()
    for s in range(1, n):
        gap = np.abs(orders[:, s:] - orders[:, :-s])
        blue = (gap < d) | (gap > n - d)
        forward = np.where(blue, 1 + left[:, s:], 0)
        backward = np.where(blue, 1 + right[:, :-s], 0)
        np.maximum(right[:, :-s], forward, out=right[:, :-s])
        np.maximum(left[:, s:], backward, out=left[:, s:])
    return right.max(axis=1)  # Only paths starting at their least vertex.

for m in (4, 7, 10):
    n, ell = 5*m, 2*m + 1
    d = (n + 1)//3
    assert n == 3*d - 1 == (9*ell - 15 + 1)//2 - 2*ell + 5
    patterns = np.array([
        [p*m + t for p, r in zip(perm, bits)
         for t in (range(m-1, -1, -1) if r else range(m))]
        for perm, bits in specs
    ], dtype=np.int16)
    units = [a for a in range(1, n) if gcd(a, n) == 1]
    hist = np.zeros(n + 1, dtype=np.int64)
    best = n + 1
    for a in units:
        orders = (a * patterns) % n
        scores = longest_paths(orders, d)
        assert scores.min() >= d  # Any d consecutive residues form a blue clique.
        hist += np.bincount(scores, minlength=n + 1)
        ix = int(scores.argmin())
        if int(scores[ix]) < best:
            best = int(scores[ix])
            params = (a, *specs[ix])
            q = tuple(map(int, orders[ix]))
    assert hist.sum() == len(units)*120*32

    # Independent integer count of embeddings for the minimizing order.
    def red(i, j):
        return d <= (q[j] - q[i]) % n <= 2*d - 1

    triangles = sum(red(i, j) and red(j, h) and red(h, i)
                    for i, j, h in combinations(range(n), 3))
    @cache
    def copies(t, i, j):
        if abs(i-j) + 1 < t or red(i, j):
            return 0
        if t == 2:
            return 1
        return sum(copies(t-1, j, h) for h in range(min(i,j)+1, max(i,j)))

    counts = {t: sum(copies(t, i, j) for i, j in combinations(range(n), 2))
              for t in sorted({ell, best, best+1})}
    assert triangles == 0 and counts[best] > 0 and counts[best+1] == 0
    assert (counts[ell] > 0) == (ell <= best)
    print(f"m={m} N={n} ell={ell} orders={hist.sum()} "
          f"avoiding_orders={hist[:ell].sum()} minimum_longest={best}")
    print("longest_path_histogram:", {i: int(v) for i,v in enumerate(hist) if v})
    print("minimizer (a, packet permutation, reversal bits):", params)
    print("residues in linear order:", q)
    print("red_triangles:", triangles, "blue_AP_copy_counts:", counts, flush=True)
    copies.cache_clear()
```
