```python
from itertools import combinations, islice
from math import comb
import numpy as np

masks = [int(s, 16) for s in (
    "2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 "
    "3fe0 ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0 0"
).split()]
assert len(masks) == 24
blue = np.ones((24, 24), dtype=bool)
for i, mask in enumerate(masks):
    assert mask < 1 << (23 - i)
    for j in range(i + 1, 24):
        blue[i, j] = blue[j, i] = not ((mask >> (j - i - 1)) & 1)

def longest(v):
    # v[position, instance] is the parent class of an expanded vertex.
    # L[i,j] starts at i, R[i,j] starts at j; either may skip the opposite
    # endpoint. Taking a blue ij switches orientation on the smaller interval.
    n, batch = v.shape
    L = R = np.ones((n, batch), dtype=np.uint8)
    best = L[-1].copy()
    for gap in range(1, n):
        edge = blue[v[:-gap], v[gap:]]
        L, R = (np.maximum(L[:-1], edge * (1 + R[1:])),
                np.maximum(R[1:], edge * (1 + L[:-1])))
        np.maximum(best, L[-1], out=best)  # all possible starts, right limit n-1
    return best

classes = np.arange(24)
A0 = np.triu(~blue, 1).astype(np.int64)
parent_cycles = int((A0 * (A0 @ A0 @ A0)).sum())
parent_longest = int(longest(classes[:, None])[0])
print("parent: red MC4, longest blue AP =", parent_cycles, parent_longest)
assert (parent_cycles, parent_longest) == (0, 7)

hist = np.zeros((2, 29), dtype=np.int64)
best_length = [29, 29]
best_vector = [None, None]
for z in [None, *range(24)]:
    group = int(z is not None)
    doubles = combinations([i for i in range(24) if i != z], 4 + group)
    while batch := list(islice(doubles, 2048)):
        b = len(batch)
        M = np.ones((b, 24), dtype=np.uint8)
        if z is not None:
            M[:, z] = 0
        M[np.arange(b)[:, None], np.asarray(batch)] = 2
        v = np.repeat(np.tile(classes, b), M.ravel()).reshape(b, 28).T.copy()
        lengths = longest(v)
        hist[group] += np.bincount(lengths, minlength=29)
        idx = int(lengths.argmin())
        if int(lengths[idx]) < best_length[group]:
            best_length[group] = int(lengths[idx])
            best_vector[group] = M[idx].tolist()

assert hist.sum(axis=1).tolist() == [comb(24, 4), 24 * comb(23, 5)]
assert int(hist.sum()) == 818202
for g in range(2):
    print("zeros =", g, "histogram {longest: vectors} =",
          {i: int(c) for i, c in enumerate(hist[g]) if c})
    print("minimum representative =", best_vector[g])
print("total avoiding vectors =", int(hist[:, :9].sum()))

# Independently rebuild a global minimizer and check every sorted nine-set.
g = min(range(2), key=lambda h: best_length[h])
m = best_vector[g]
x = [i for i, count in enumerate(m) for _ in range(count)]
assert len(x) == 28
A = np.zeros((28, 28), dtype=np.int64)
for i, j in combinations(range(28), 2):
    if x[i] < x[j]:
        A[i, j] = (masks[x[i]] >> (x[j] - x[i] - 1)) & 1
red_cycles = int((A * (A @ A @ A)).sum())
r = A.tolist()
paths = checked = 0
first = None
for a, b, c, d, e, f, g1, h, i in combinations(range(28), 9):
    checked += 1
    if not (r[a][i] or r[b][i] or r[b][h] or r[c][h] or
            r[c][g1] or r[d][g1] or r[d][f] or r[e][f]):
        paths += 1
        if first is None:
            first = tuple(t + 1 for t in (a, i, b, h, c, g1, d, f, e))
assert checked == comb(28, 9) and red_cycles == 0
assert (paths == 0) == (best_length[g] < 9)
print("checked minimizer =", m)
print("red MC4 =", red_cycles, "blue AP9 =", paths,
      "nine-sets checked =", checked, "first blue walk (1-based) =", first)
```
