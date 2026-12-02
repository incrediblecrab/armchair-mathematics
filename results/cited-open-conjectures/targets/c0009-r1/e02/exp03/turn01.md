```python
from itertools import combinations, batched
import numpy as np

n, m = 22, 11
masks = np.arange(1 << m)
t = ((masks[None, :] >> np.arange(m)[:, None]) & 1).astype(bool)
odd = np.logical_xor.reduce(t)
best_cases = []

for r in range(1, 6):
    labels = [(r * i) % m for i in range(m)]
    B = np.zeros((n, n, len(masks)), dtype=bool)
    for i, j in combinations(range(m), 2):
        x, y = labels[i], labels[j]
        d = (y - x) % m
        if d > m // 2:
            x, d = y, m - d
        if d > 3:
            continue
        parallel = np.logical_xor.reduce(t[[(x + h) % m for h in range(d)]])
        for u, v, blue in ((i, j, parallel), (21-i, 21-j, parallel),
                           (i, 21-j, ~parallel), (21-i, j, ~parallel)):
            B[u, v] = B[v, u] = blue
    for i in range(m):
        B[i, 21-i] = B[21-i, i] = True
    assert np.array_equal(B, B[::-1, ::-1])
    assert not any(np.any(B[i,j] & B[j,k] & B[i,k])
                   for i,j,k in combinations(range(n), 3))

    # Before processing span d, left[i] and right[j] hold the longest
    # paths starting at i or j, respectively, with outer span < d.
    left = np.ones((n, len(masks)), dtype=np.uint8)
    right = left.copy()
    for d in range(1, n):
        i = np.arange(n-d)
        red = ~B[i, i+d]
        direct = red * (1 + right[d:])
        reflected = red * (1 + left[:-d])
        np.maximum(left[:-d], direct, out=left[:-d])
        np.maximum(right[d:], reflected, out=right[d:])
    lengths = left.max(axis=0)
    assert np.array_equal(lengths, right.max(axis=0))
    assert np.all(lengths[~odd] >= 11)
    idx = int(lengths.argmin())
    low = int(lengths[idx])
    print("r", r, "minimum", low, "attainers", int((lengths == low).sum()),
          "first_mask", idx, "even/odd minima",
          (int(lengths[~odd].min()), int(lengths[odd].min())), flush=True)
    best_cases.append((low, r, idx, B[:, :, idx].copy()))

low, r, mask, blue = min(best_cases, key=lambda case: case[:3])
print("closest bounded coloring: r, mask =", r, mask,
      "; rows indexed by left-half position; P=parallel, X=crossed, .=empty")
for i in range(m):
    print("".join("-" if i == j else "P" if blue[i,j] else
                  "X" if blue[i,21-j] else "." for j in range(m)))

def brute_counts(k):
    path = [h//2 if h % 2 == 0 else k-1-h//2 for h in range(k)]
    counts = [0, 0]
    for batch in batched(combinations(range(n), k), 8192):
        s = np.asarray(batch, dtype=np.intp)
        for o, p in enumerate((path, [k-1-u for u in path])):
            counts[o] += int((~blue[s[:,p[:-1]], s[:,p[1:]]].any(axis=1)).sum())
    return tuple(counts)

print("blue triangles:", sum(bool(blue[i,j] and blue[j,k] and blue[i,k])
                             for i,j,k in combinations(range(n), 3)))
for k in sorted({10, low, low+1}):
    counts = brute_counts(k)
    print("order", k, "direct/reflected red subsets:", counts, flush=True)
    assert counts[0] == counts[1] and (counts[0] > 0) == (k <= low)
```
