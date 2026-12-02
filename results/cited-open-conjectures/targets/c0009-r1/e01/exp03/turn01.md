```python
from itertools import combinations, product
import numpy as np

sizes = (6, 5, 5, 5)
n = sum(sizes)
codes = np.array(list(product(range(16), repeat=3)))
bits = ((np.arange(16)[:, None] >> np.arange(4)) & 1).astype(np.uint8)
T = bits.reshape(16, 2, 2)[codes]  # bit 2*r+c means blue on run pair (r,c)
closure = (T[:, 0] @ T[:, 1] @ T[:, 2]) != 0
m = len(codes)

# A cap of n admits a red extension; a cap of zero disallows it.
cap = np.zeros((8, 8, m), dtype=np.uint8)
for x in range(8):
    for y in range(x, 8):
        s, r = divmod(x, 2)
        t, c = divmod(y, 2)
        if s == t:
            cap[x, y] = n
        elif t == s + 1:
            cap[x, y] = n * (1 - T[:, s, r, c])
        elif (s, t) == (0, 3):
            cap[x, y] = n * closure[:, r, c]
        cap[y, x] = cap[x, y]

hist = np.zeros(n + 1, dtype=np.int64)
best = n + 1
example = None
split_minima = []
for cuts in product(*(range(1, s) for s in sizes)):
    weights = [w for s, c in zip(sizes, cuts) for w in (c, s - c)]
    runs = np.repeat(np.arange(8), weights)
    L = np.ones((n, m), dtype=np.uint8)
    R = np.ones_like(L)
    for gap in range(1, n):
        for i in range(n - gap):
            j = i + gap
            edge = cap[runs[i], runs[j]]
            # Before this update, both tails have strictly smaller span.
            from_i = np.minimum(R[j] + 1, edge)
            from_j = np.minimum(L[i] + 1, edge)
            np.maximum(L[i], from_i, out=L[i])
            np.maximum(R[j], from_j, out=R[j])
    longest = np.maximum(L.max(axis=0), R.max(axis=0))
    hist += np.bincount(longest, minlength=n + 1)
    k = int(longest.argmin())
    split_minima.append(int(longest[k]))
    if longest[k] < best:
        best = int(longest[k])
        example = (cuts, weights, k, runs.copy(), int(L[:, k].max()), int(R[:, k].max()))

assert len(split_minima) == 320 and hist.sum() == 320 * 4096
print("Longest reflective red path (vertices) -> parameter count:",
      {i: int(v) for i, v in enumerate(hist) if v})
print("Minimum over matrices -> number of weight assignments:",
      {v: split_minima.count(v) for v in sorted(set(split_minima))})
print("Counterexample parameter count:", int(hist[:7].sum()))

cuts, weights, k, runs, left_max, right_max = example
red = cap[runs[:, None], runs[None, :], k] != 0
np.fill_diagonal(red, False)
print("Minimizer: eight consecutive run sizes =", weights,
      "U,V,W (rows in vertex order) =", T[k].tolist(),
      "first-to-last red matrix =", closure[k].astype(int).tolist(),
      "red maxima (identity, reflection) =", (left_max, right_max))

# Independent certificate on the minimizer: inspect the paper's edge patterns
# on every increasing injection, without the sweep or any layer shortcut.
seven = np.array(list(combinations(range(n), 7)), dtype=np.uint8)
counts = []
for p in ((0, 6, 1, 5, 2, 4, 3), (6, 0, 5, 1, 4, 2, 3)):
    counts.append(int(red[seven[:, p[:-1]], seven[:, p[1:]]].all(axis=1).sum()))
four = np.array(list(combinations(range(n), 4)), dtype=np.uint8)
blue_cycles = int((~red[four, np.roll(four, -1, axis=1)]).all(axis=1).sum())
print("Direct counts on minimizer: red P7 (identity, reflection) =", counts,
      "over", len(seven), "subsets; blue monotone C4 =", blue_cycles,
      "over", len(four), "subsets")
assert blue_cycles == 0
assert (counts[0] == 0) == (left_max < 7)
assert (counts[1] == 0) == (right_max < 7)
```
