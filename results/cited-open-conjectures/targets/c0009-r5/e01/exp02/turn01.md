```python
from itertools import combinations, islice
from math import comb
import numpy as np

n = 20
families = {
    "halves, second descending": (range(10), range(19, 9, -1)),
    "halves, second ascending": (range(10), range(10, 20)),
    "parity, odd descending": (range(0, 20, 2), range(19, 0, -2)),
    "parity, odd ascending": (range(0, 20, 2), range(1, 20, 2)),
}
labels = {name: np.array([*a, *b], dtype=np.int8)
          for name, (a, b) in families.items()}
hist = {name: np.zeros(n + 1, dtype=np.int64) for name in families}
best = {}

def longest(order):
    # order[position, shuffle]. For a red outer edge (i,j), low-first
    # continues with a high-first edge (k,j); high-first with (i,k).
    batch = order.shape[1]
    row = np.ones((n, batch), dtype=np.int8)
    high_best = np.ones(batch, dtype=np.int8)
    for j in range(1, n):
        col = np.ones(batch, dtype=np.int8)
        for i in range(j - 1, -1, -1):
            d = np.abs(order[j] - order[i])
            red = (d < 7) | (d > 13)
            low = np.where(red, col + 1, 0)
            high = np.where(red, row[i] + 1, 0)
            np.maximum(row[i], low, out=row[i])
            np.maximum(col, high, out=col)
        np.maximum(high_best, col, out=high_best)
    return np.maximum(row.max(axis=0), high_best)

positions = combinations(range(n), 10)
while chunk := list(islice(positions, 8192)):
    b = len(chunk)
    first = np.zeros((b, n), dtype=bool)
    first[np.arange(b)[:, None], np.asarray(chunk)] = True
    slots = np.where(first, first.cumsum(axis=1, dtype=np.int8) - 1,
                     9 + (~first).cumsum(axis=1, dtype=np.int8)).T.copy()
    for name in families:
        order = labels[name][slots]
        score = longest(order)
        hist[name] += np.bincount(score, minlength=n + 1)
        idx = int(score.argmin())
        m = int(score[idx])
        if name not in best or m < best[name][0]:
            best[name] = m, order[:, idx].copy()

# Independent check straight from the path's rank sequence, with the
# reflection applied to each rank. Count all subsets, not just witnesses.
def direct_counts(order, k):
    ranks = np.array([t // 2 if t % 2 == 0 else k - 1 - t // 2
                      for t in range(k)])
    counts = [0, 0]
    subsets = combinations(range(n), k)
    while chunk := list(islice(subsets, 4096)):
        s = order[np.asarray(chunk)]
        for h, ranks_h in enumerate((ranks, k - 1 - ranks)):
            d = np.abs(np.diff(s[:, ranks_h], axis=1))
            counts[h] += int(np.all(np.minimum(d, n - d) <= 6, axis=1).sum())
    return counts

def blue(u, v):
    return min(abs(u - v), n - abs(u - v)) >= 7

triangles = sum(blue(i, j) and blue(i, k) and blue(j, k)
                for i, j, k in combinations(range(n), 3))
print("blue triangles:", triangles, "of", comb(n, 3))
assert triangles == 0
for name in families:
    m, order = best[name]
    assert hist[name].sum() == comb(n, 10)
    counts = {k: direct_counts(order, k) for k in sorted({9, m, m + 1})}
    assert sum(counts[m]) > 0 and counts[m + 1] == [0, 0]
    assert (counts[9] == [0, 0]) == (m < 9)
    print(name, "histogram (maximum length: shuffles):",
          {i: int(c) for i, c in enumerate(hist[name]) if c})
    print("minimum:", m, "attaining order of cyclic labels:", order.tolist())
    print("direct counts on that order (length: [identity, reflection]):", counts)
```
