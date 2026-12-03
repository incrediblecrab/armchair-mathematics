```python
from itertools import combinations, product
from functools import lru_cache
from math import comb
import numpy as np

def widths(n):
    return [(i, j-i, n-j) for i, j in combinations(range(1, n), 2)]

masks = np.arange(512, dtype=np.uint16)
bits = ((masks[None, :] >> np.arange(9)[:, None]) & 1).astype(np.uint8)
close = np.full((512, 512), 511, dtype=np.uint16)
for r, s in product(range(3), repeat=2):
    reach = np.zeros((512, 512), dtype=bool)
    for t in range(3):
        reach |= bits[3*r+t, :, None] & bits[3*t+s, None, :]
    close ^= reach.astype(np.uint16) << (3*r+s)

def labels(w):
    return [(i, r) for i, block in enumerate(w)
            for r, size in enumerate(block) for _ in range(size)]

# Each column of each relation is one candidate; 1 means blue.
def longest(w, relations, count):
    lab = labels(w)
    cols = np.ones((len(lab), count), dtype=np.uint8)
    best = np.ones(count, dtype=np.uint8)
    for i in reversed(range(len(lab))):
        u, r = lab[i]
        row = np.ones(count, dtype=np.uint8)
        for j in range(i+1, len(lab)):
            v, s = lab[j]
            if u == v:
                f, g = cols[j]+1, row+1
            elif (u, v) in relations:
                red = 1 - relations[u, v][3*r+s]
                f, g = (cols[j]+1)*red, (row+1)*red
            else:
                continue
            np.maximum(row, f, out=row)
            np.maximum(cols[j], g, out=cols[j])
        np.maximum(best, row, out=best)
    return np.maximum(best, cols.max(axis=0))

@lru_cache(None)
def pair_lengths(x, y):
    return longest((x, y), {(0, 1): bits}, 512)

def search(limit):
    passed_adj = passed_pairs = checked = 0
    for x, y, z in product(widths(7), widths(6), widths(7)):
        p = masks[pair_lengths(x, y) <= limit]
        q = masks[pair_lengths(y, z) <= limit]
        passed_adj += len(p)*len(q)
        c = close[np.ix_(p, q)]
        ii, jj = np.nonzero(pair_lengths(x, z)[c] <= limit)
        passed_pairs += len(ii)
        for start in range(0, len(ii), 8192):
            h, k = ii[start:start+8192], jj[start:start+8192]
            P, Q, C = p[h], q[k], c[h, k]
            actual = longest((x, y, z),
                             {(0, 1): bits[:, P], (1, 2): bits[:, Q],
                              (0, 2): bits[:, C]}, len(h))
            checked += len(h)
            ok = np.flatnonzero(actual <= limit)
            if len(ok):
                t = ok[0]
                print("limit, adjacent survivors, all-pair survivors, full DPs through hit:",
                      limit, passed_adj, passed_pairs, checked, flush=True)
                return (x, y, z), tuple(map(int, (P[t], Q[t], C[t]))), int(actual[t])
    print("exhausted limit, raw, adjacent survivors, all-pair survivors, full DPs:",
          limit, len(widths(7))**2*len(widths(6))*512**2,
          passed_adj, passed_pairs, checked, flush=True)

def certificate(w, m, L):
    rel = dict(zip(((0, 1), (1, 2), (0, 2)), m))
    lab = labels(w)
    n = len(lab)
    blue = [[False]*n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        u, r = lab[i]
        v, s = lab[j]
        if u != v:
            blue[i][j] = blue[j][i] = bool(rel[u, v] >> (3*r+s) & 1)
    def red_counts(a):
        seq = [k//2 if k%2 == 0 else a-1-k//2 for k in range(a)]
        edges = list(zip(seq, seq[1:]))
        totals = [0, 0]
        for S in combinations(range(n), a):
            for d, T in enumerate((S, S[::-1])):
                totals[d] += all(not blue[T[i]][T[j]] for i, j in edges)
        return totals
    tri = sum(blue[i][j] and blue[j][k] and blue[k][i]
              for i, j, k in combinations(range(n), 3))
    print("widths; blue masks (01,12,02), row-major least-significant bit first; L:",
          w, m, L)
    print("blue triangles:", tri, "of", comb(n, 3))
    for a in sorted({9, L, L+1}):
        print("a, subsets, red counts (identity, reflection):",
              a, comb(n, a), red_counts(a), flush=True)

for limit in range(8, 15):
    result = search(limit)
    if result is not None:
        certificate(*result)
        break
```
