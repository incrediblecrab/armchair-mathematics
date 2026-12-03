```python
from itertools import combinations, product
import numpy as np

# Root 0; triangles 123, 456, 789. Types 0,1,2,3 add edges 01,12,02 in order.
triangles = [(1, 2, 3), (4, 5, 6), (7, 8, 9)]
B = {(0, 1), (0, 4), (0, 7), (2, 5), (3, 8), (6, 9)}
for t in triangles:
    B.update(combinations(t, 2))
cross = set(combinations(range(10), 2)) - B
assert all(sum(i in e for e in cross) == 6 for i in range(10))
cls = (0, 1, 2, 2, 1, 2, 2, 1, 2, 2)

# F[c] counts labeled perfect matchings using only cross edges.
shape = (4,) * 10
F = np.zeros(shape, dtype=np.int64)
F[(0,) * 10] = 1
for i in reversed(range(10)):
    for a in (1, 2, 3):
        for j in range(i + 1, 10):
            if (i, j) not in cross:
                continue
            for b in (1, 2, 3):
                dst = [0] * i + [a] + [slice(None)] * (9 - i)
                dst[j] = b
                src = dst.copy()
                src[i], src[j] = a - 1, b - 1
                F[tuple(dst)] += b * F[tuple(src)]

# At size 2 choose local labels {0,2}, minimizing the induced edge count
# simultaneously for all four types. Each fiber can supply at most one edge.
def minimum_counts(types):
    p = F.copy()
    for i, t in enumerate(types):
        if not t:
            continue
        v = p.reshape(4**i, 4, 4**(9-i))
        if t == 3:
            v[:, 2, :] += v[:, 0, :]
        v[:, 3, :] += t * v[:, 1, :]
    return p

size = np.zeros(shape, dtype=np.uint8)
for i in range(10):
    size.reshape(4**i, 4, 4**(9-i))[:] += np.arange(4, dtype=np.uint8)[None, :, None]
ix = np.flatnonzero(size.ravel() == 14)
outside_counts = F.ravel()[F.size - 1 - ix]
choices = list(product(range(4), repeat=3))
bad, minimum, direct = {}, {}, {}
for h in choices:
    counts = minimum_counts([h[j] for j in cls]).ravel()[ix]
    z = counts == 0
    bad[h] = int(z.sum())
    minimum[h] = int(counts.min())
    w = np.flatnonzero(z & (outside_counts > 0))
    if w.size:
        j = int(w[0])
        direct[h] = (tuple(map(int, np.unravel_index(ix[j], shape))),
                     int(outside_counts[j]))

def le(h, g):
    return all(a <= b for a, b in zip(h, g))

passed = [h for h in choices if not bad[h]]
failed = [h for h in choices if bad[h]]
mins = [h for h in passed if not any(g != h and le(g, h) for g in passed)]
maxs = [h for h in failed if not any(g != h and le(h, g) for g in failed)]
assert all(not le(p, f) for p in passed for f in failed)
print("14-size profiles:", len(ix), "passing choices:", len(passed), "failing:", len(failed))
print("Minimal passing repairs (root, root-neighbor, remaining), minimum labeled PM count:")
for h in mins:
    print(h, minimum[h])
print("Maximal failures: choice, number of bad worst-case profiles, "
      "(bad profile, cross-only PM count on its 16-vertex exterior):")
for h in maxs:
    print(h, bad[h], direct.get(h))
print("Failed choices with a direct nonextending eight-matching:", len(direct))
```
