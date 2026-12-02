```python
from itertools import product, combinations
from collections import Counter
from math import comb
import numpy as np

def search(p, k):
    grid = [(x, y, z, 1) for x, y, z in product(range(2), range(2), range(k))]
    planes = [(0,)*j + (1,) + t for j in range(4)
              for t in product(range(p), repeat=3-j)]
    P = np.array(grid, dtype=np.int32)
    H = np.array(planes, dtype=np.int32)
    E = (H @ P.T) % p
    n = len(P)
    assert len(H) == p**3 + p**2 + p + 1
    max_on_plane = int((E == 0).sum(axis=1).max())
    assert max_on_plane < p  # Every selected subset spans in every admissible chart.

    i, j = np.triu_indices(n, 1)
    W = (E[:, j, None]*P[i] - E[:, i, None]*P[j]) % p
    lead = np.take_along_axis(W, (W != 0).argmax(axis=2)[:, :, None], axis=2)
    inv = np.array([0] + [pow(x, -1, p) for x in range(1, p)], dtype=np.int32)
    W = (W * inv[lead]) % p
    codes = (W @ np.array([1, p, p*p, p**3], dtype=np.int32)).astype(np.uint16)

    totals, original, minima, gains = Counter(), Counter(), Counter(), Counter()
    witnesses = {}
    improved_pairs = 0
    for omit in combinations(range(n), n-p):
        keep = np.ones(n, dtype=bool)
        keep[list(omit)] = False
        hs = np.flatnonzero((E[:, keep] != 0).all(axis=1))
        cols = np.flatnonzero(keep[i] & keep[j])
        rows = np.sort(codes[np.ix_(hs, cols)], axis=1)
        assert np.all(rows[:, 0] != 0) and len(cols) == comb(p, 2)
        counts = 1 + np.count_nonzero(rows[:, 1:] != rows[:, :-1], axis=1)
        assert planes[hs[-1]] == (0, 0, 0, 1)
        base = int(counts[-1])
        best = int(counts.min())
        original[base] += 1
        minima[best] += 1
        gains[base-best] += 1
        improved_pairs += int(np.count_nonzero(counts < base))
        freq = np.bincount(counts)
        totals.update({int(d): int(freq[d]) for d in np.flatnonzero(freq)})

        for label, available in [('all', counts), ('changed', counts[:-1])]:
            if not len(available):
                continue
            row = int(available.argmin())
            d, h = int(counts[row]), int(hs[row])
            key = (d, -(base-d), omit, h)
            if label not in witnesses or key < witnesses[label][0]:
                witnesses[label] = (key, base)

    assert sum(minima.values()) == comb(n, p)
    assert sum(totals.values()) == sum(comb(int(s), p) for s in (E != 0).sum(axis=1))
    print("p,k =", p, k, "subsets =", sum(minima.values()), "planes =", len(H),
          "max grid points on a plane =", max_on_plane)
    print("admissible pairs =", sum(totals.values()), "global minimum =", min(totals),
          "pairs attaining it =", totals[min(totals)], "pairs strictly improving original =", improved_pairs)
    print("original chart histogram =", sorted(original.items()))
    print("subset minima histogram =", sorted(minima.items()), "best gain histogram =", sorted(gains.items()))

    def norm(v):
        a = next(x for x in v if x % p)
        return tuple(x * pow(a, -1, p) % p for x in v)

    for label, ((d, _, omit, hi), base) in witnesses.items():
        h = planes[hi]
        pivot = next(t for t in range(4) if h[t])
        A, selected = [], []
        for u, pt in enumerate(grid):
            if u in omit:
                continue
            scale = pow(sum(a*b for a, b in zip(h, pt)) % p, -1, p)
            A.append(tuple(pt[t]*scale % p for t in range(4) if t != pivot))
            selected.append(u)
        assert len(set(A)) == p
        dirs = Counter(norm(tuple(b-a for a, b in zip(s, t))) for s, t in combinations(A, 2))
        ids = set()
        for v in dirs:
            w = list(v)
            w.insert(pivot, 0)
            w[pivot] = -sum(a*b for a, b in zip(h, w))*pow(h[pivot], -1, p) % p
            ids.add(sum(x*p**t for t, x in enumerate(norm(w))))
        assert ids == set(map(int, codes[hi, np.isin(i, selected) & np.isin(j, selected)]))
        assert len(dirs) == d
        for a, b, c, e in combinations(range(p), 4):
            u, v, w = [tuple(y-x for x, y in zip(A[a], A[t])) for t in (b, c, e)]
            det = sum(u[t]*(v[(t+1)%3]*w[(t+2)%3]-v[(t+2)%3]*w[(t+1)%3])
                      for t in range(3)) % p
            if det:
                break
        assert det
        print(label, "omitted xyz =", [grid[t][:3] for t in omit], "h =", h,
              "original -> verified =", (base, d))
        print("frame (affine triples) =", [A[t] for t in (a, b, c, e)], "det =", det,
              "pair multiplicity -> number of directions =", sorted(Counter(dirs.values()).items()))

for parameters in [(11, 3), (13, 4)]:
    search(*parameters)
```
