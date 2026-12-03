```python
from itertools import combinations
import numpy as np

def search(n):
    m, d = 11, 3
    i = np.arange(m)
    P = np.array([(0, *c, n) for c in combinations(range(1, n), m-1)],
                 dtype=np.int16)
    total = len(P)
    P = P[np.all(P[:, np.minimum(m, i+d)] - P[:, i] <= 6, axis=1)]
    vertices = np.arange(n)[None, :]
    owners = sum((vertices >= P[:, k:k+1]).astype(np.int8) for k in range(1, m))
    hist = np.zeros(n+1, dtype=np.int64)
    best = None

    # Beyond bit m-d-1, either jump saturates at the sentinel m.
    for mask in range(1 << (m-d)):
        bits = (mask >> i) & 1
        f = np.append(np.minimum(m, i+d+bits), m)
        keep = np.flatnonzero(np.all(P[:, f[:-1]] - P[:, :-1] <= 6, axis=1))
        if not len(keep):
            continue
        owner = owners[keep]
        lo, hi = f[owner], f[f[f[owner]]]
        L = R = np.ones(owner.shape, dtype=np.int8)
        longest = np.ones(len(keep), dtype=np.int8)
        for gap in range(1, n):
            other = owner[:, gap:]
            red = (other < lo[:, :-gap]) | (other >= hi[:, :-gap])
            # L and R start at the specified interval endpoint and may skip
            # the opposite endpoint. Taking the outer edge switches endpoints.
            L, R = (np.maximum(L[:, :-1], red * (1 + R[:, 1:])),
                    np.maximum(R[:, 1:], red * (1 + L[:, :-1])))
            longest = np.maximum(longest, np.maximum(L.max(axis=1), R.max(axis=1)))
        h = np.bincount(longest, minlength=n+1)
        hist += h
        if mask == 0:
            print("cycle power: short-prune survivors by red maximum",
                  {k: int(v) for k, v in enumerate(h) if v}, flush=True)
        s = int(longest.argmin())
        w = tuple(map(int, np.diff(P[keep[s]])))
        candidate = (int(longest[s]), mask, w)
        if best is None or candidate < best:
            best = candidate

    print("n =", n, "width vectors per cutoff =", total, "distinct cutoffs =", 1 << (m-d))
    print("all short-prune survivors by exact reflective red maximum:",
          {k: int(v) for k, v in enumerate(hist) if v})
    if best is None:
        return False

    score, mask, w = best
    f = [min(m, k+d+((mask >> k) & 1)) for k in range(m)] + [m]
    blocks = [k for k in range(m) for _ in range(w[k])]
    def blue(x, y):
        p, q = sorted((blocks[x], blocks[y]))
        return f[p] <= q < f[f[f[p]]]

    def count_red(k):
        order = [t//2 if t % 2 == 0 else k-1-t//2 for t in range(k)]
        paths = (order, [k-1-z for z in order])
        return tuple(sum(all(not blue(s[p], s[q]) for p, q in zip(path, path[1:]))
                         for s in combinations(range(n), k)) for path in paths)

    c4 = sum(blue(x,y) and blue(y,z) and blue(z,t) and blue(x,t)
             for x,y,z,t in combinations(range(n), 4))
    p7 = count_red(7)
    print("best survivor: f =", f, "widths =", w, "red maximum =", score)
    print("direct counts: red P7 (identity, reflection) =", p7, "blue monotone C4 =", c4,
          flush=True)
    assert c4 == 0 and ((sum(p7) == 0) == (score < 7))
    return score < 7

if not search(21):
    search(20)
```
