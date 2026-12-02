```python
import itertools
from collections import Counter
from functools import lru_cache
import numpy as np

params = np.array(list(itertools.product(range(12), repeat=4)), dtype=np.int16)
p, r, q, t = params.T
f = (p + np.arange(11)[:, None] * r) % 12
g = (q + np.arange(11)[:, None] * t) % 12

def vertices(m):
    return [(h, k) for h, size in enumerate([11] + [12] * m + [11])
            for k in range(size)]

def red(u, v, m):
    h, i = u
    z, j = v
    if h == z:
        return True
    if h == 0 and z == m + 1:
        return f[i] + 2 <= g[j]
    if z != h + 1:
        return False
    if h == 0:
        return f[i] > j
    if z == m + 1:
        return i > g[j]
    return i >= j

def maxima(m):
    vs = vertices(m)
    col = np.ones((len(vs), len(params)), dtype=np.uint8)
    best = np.ones(len(params), dtype=np.uint8)
    for i in reversed(range(len(vs))):
        row = np.ones_like(best)
        for j in range(i + 1, len(vs)):
            mask = red(vs[i], vs[j], m)
            if mask is False:
                continue
            # Starting i,j can continue with any path starting j,k (i<k<j);
            # starting j,i can continue with any path starting i,k.
            a, b = col[j] + 1, row + 1
            np.maximum(row, a, out=row, where=mask)
            np.maximum(col[j], b, out=col[j], where=mask)
        np.maximum(best, row, out=best)
    return np.maximum(best, col.max(axis=0))

D = maxima(1)
full = maxima(3)
for label, arr in [('merged D', D), ('full red maximum', full)]:
    print(label, sorted(Counter(map(int, arr)).items()))
print("full != max(D,13):", np.count_nonzero(full != np.maximum(D, 13)))
print("full <= 13:", np.count_nonzero(full <= 13))
idx = int(np.argmin(full))
print("first minimizer (p,r,q,t):", tuple(map(int, params[idx])),
      "f:", f[:, idx].tolist(), "g:", g[:, idx].tolist())

vs = vertices(3)
n = len(vs)
R = np.zeros((n, n), dtype=bool)
for i, j in itertools.combinations(range(n), 2):
    mask = red(vs[i], vs[j], 3)
    R[i, j] = mask if isinstance(mask, bool) else mask[idx]

@lru_cache(None)
def path(i, j, side):
    if not R[i, j]:
        return ()
    if side == 0:
        tail = max(((j,), *(path(k, j, 1) for k in range(i + 1, j))), key=len)
        return (i,) + tail
    tail = max(((i,), *(path(i, k, 0) for k in range(i + 1, j))), key=len)
    return (j,) + tail

w = max((path(i, j, d) for i, j in itertools.combinations(range(n), 2)
         for d in (0, 1)), key=len)
B = np.triu(~R, 1).astype(np.int64)
cycles = int((np.linalg.matrix_power(B, 4) * B).sum())
assert len(w) == full[idx] and all(R[min(x,y), max(x,y)] for x,y in zip(w,w[1:]))
print("independent red maximum:", len(w), "witness in traversal order:", w)
print("blue monotone 5-cycle subsets:", cycles)
```
