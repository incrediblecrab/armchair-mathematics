```python
from itertools import combinations, permutations, product
import numpy as np

# Rotate the first type to 0; keep the lexicographically smaller reflection.
P = np.array([(0,) + p for p in permutations(range(1, 8))
              if p < tuple((-x) % 8 for x in p)], dtype=np.int16)
assert P.shape == (2520, 8)
types = P.T
delta = (types[:, None, :] - types[None, :, :]) % 8
blue_mask = np.ascontiguousarray(
    (~np.isin(delta, (1, 4, 7))).astype(np.uint8) * 255
)

def pattern(hs):
    return [2*q + side for q, h in enumerate(hs)
            for _ in range(10 // h) for side in (0, 1) for _ in range(h)]

hist = np.zeros(81, dtype=np.int64)
uniform = {}
best = 81
for hs in product((1, 2, 5, 10), repeat=4):
    s = np.array(pattern(hs))
    row = np.ones((80, len(P)), dtype=np.uint8)
    col = np.ones_like(row)
    for gap in range(1, 80):
        r, c = row[:-gap], col[gap:]
        mask = blue_mask[s[:-gap], s[gap:]]
        # For outer edge i<j, prepend i to a path starting at j,
        # or prepend j to a path starting at i. Read both before updating.
        smaller_first = (c + np.uint8(1)) & mask
        larger_first = (r + np.uint8(1)) & mask
        np.maximum(r, smaller_first, out=r)
        np.maximum(c, larger_first, out=c)
    scores = row.max(axis=0)  # Only the smaller-first orientation counts.
    hist += np.bincount(scores, minlength=81)
    m = int(scores.min())
    if m < best:
        best = m
        best_p = P[scores.argmin()].tolist()
        best_h = hs
    if len(set(hs)) == 1:
        uniform[hs[0]] = (m, int(scores.max()))

assert hist.sum() == 645120
print("words:", int(hist.sum()), "avoiding AP33:", int(hist[:33].sum()))
print("longest AP -> number of words:", {int(i): int(hist[i]) for i in np.flatnonzero(hist)})
print("uniform h -> (min,max):", uniform)
print("minimum:", best, "pairs:", list(zip(best_p[::2], best_p[1::2])), "h:", best_h)

# Independently maximize over all separating cuts, building paths outside-in
# by appending vertices. A two-vertex seed may move down first, never left first.
w = [best_p[t] for t in pattern(best_h)]
def red(i, j):
    return (w[i] - w[j]) % 8 in (1, 4, 7)

longest = ()
for cut in range(1, 80):
    col_even = [()] * 80
    for i in range(cut):
        row_odd = ()
        for j in range(79, cut - 1, -1):
            if red(i, j):
                continue
            even = row_odd + (j,) if row_odd else (i, j)
            odd = col_even[j] + (i,) if col_even[j] else ()
            if len(even) > len(col_even[j]):
                col_even[j] = even
            if len(odd) > len(row_odd):
                row_odd = odd
            longest = max(longest, even, odd, key=len)

v = sorted(longest)
assert len(v) == len(set(v))
assert list(longest) == [v[t//2] if t % 2 == 0 else v[-1-t//2] for t in range(len(v))]
assert all(not red(i, j) for i, j in zip(longest, longest[1:]))
assert len(longest) == best
edges = sum(red(i, j) for i, j in combinations(range(80), 2))
triangles = sum(red(i, j) and red(i, k) and red(j, k)
                for i, j, k in combinations(range(80), 3))
assert (edges, triangles) == (1200, 0)
print("independent maximum:", len(longest), "red edges:", edges, "red triangles:", triangles)
print("verified blue traversal (1-based):", [x + 1 for x in longest])
```
