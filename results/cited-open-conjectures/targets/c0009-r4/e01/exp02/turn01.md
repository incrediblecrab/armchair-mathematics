```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

k, a, n = 3, 9, 20
m = 3*k - 1
labels = np.arange(m)
delta = np.abs(labels[:, None] - labels)
blue = np.minimum(delta, m-delta) >= k

# Fix the first label at zero by rotation; quotient label negation, not host reversal.
orders = np.array([(0,) + p for p in permutations(range(1, m))
                   if p < tuple((-v) % m for v in p)], dtype=np.int16)
inverse = np.argsort(orders, axis=1)

def longest(z):
    # L(i,j) starts at i, R(i,j) at j; the other endpoint may be skipped.
    rows, size = z.shape
    L = np.ones((rows, size), dtype=np.int16)
    R = L.copy()
    bestL = L[:, 0].copy()
    bestR = bestL.copy()
    for d in range(1, size):
        red = ~blue[z[:, :-d], z[:, d:]]
        left, right = L[:, :-1], R[:, 1:]
        L = np.maximum(left, (right + 1) * red)
        R = np.maximum(right, (left + 1) * red)
        bestL = np.maximum(bestL, L.max(axis=1))
        bestR = np.maximum(bestR, R.max(axis=1))
    return bestL, bestR

def direct(z):
    zig = [i//2 if i % 2 == 0 else a-1-i//2 for i in range(a)]
    image = np.array(list(combinations(range(n), a)))
    counts = []
    for path in (zig, [a-1-i for i in zig]):
        q = z[image[:, path]]
        counts.append(int((~blue[q[:, :-1], q[:, 1:]]).all(axis=1).sum()))
    triangles = sum(bool(blue[z[i], z[j]] and blue[z[j], z[h]] and blue[z[i], z[h]])
                    for i, j, h in combinations(range(n), 3))
    return counts, triangles

hist = Counter()
pruned = 0
best = n+1
for thick in combinations(range(m), 4):
    w = np.full(m, 2, dtype=np.int16)
    w[list(thick)] = 3
    cyclic_w = w[inverse]
    clique = sum(np.roll(cyclic_w, -s, axis=1) for s in range(k)).max(axis=1)
    pruned += int((clique >= a).sum())
    keep = orders[clique < a]
    if not len(keep):
        continue
    z = np.repeat(keep, w, axis=1)
    l, r = longest(z)
    h = np.maximum(l, r)
    hist.update(map(int, h))
    t = int(h.argmin())
    if h[t] < best:
        best = int(h[t])
        best_case = (keep[t].tolist(), w.tolist(), int(l[t]), int(r[t]), z[t].copy())
    if best < a:
        break

p, w, l, r, z = best_case
counts, triangles = direct(z)
assert (counts[0] > 0, counts[1] > 0) == (l >= a, r >= a)
assert triangles == 0
print("label-normalized cases: clique-pruned", pruned, "DP-tested", sum(hist.values()))
print("max of both orientation lengths, histogram on tested cases:", sorted(hist.items()))
print("best tested: host labels", p, "host widths", w, "orientation maxima", (l,r))
print("direct certificate: red P9 image counts (identity, reflection)", counts,
      "blue triangles", triangles)
```
