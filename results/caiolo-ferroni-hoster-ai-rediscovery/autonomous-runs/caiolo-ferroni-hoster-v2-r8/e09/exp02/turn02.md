```python
from itertools import product, permutations
from math import comb
from collections import Counter
import numpy as np

N = 1 << 16
masks = np.arange(N, dtype=np.int32)
size = np.array([t.bit_count() for t in range(N)], dtype=np.int16)

def plane_ranks(a, b):
    def slopes(t):
        return [(0, 1), (1, 0), (1, 1), (1, t)]
    cols = [tuple(x*y % 7 for x in u for y in v)
            for u in slopes(a) for v in slopes(b)]
    planes = np.zeros(N, dtype=np.int32)
    for f in product(range(7), repeat=4):
        if next((x for x in f if x), 0) != 1:
            continue
        p = sum(1 << j for j, v in enumerate(cols)
                if sum(x*y for x, y in zip(f, v)) % 7 == 0)
        planes[p] += 1
    assert planes.sum() == 400
    for j in range(16):
        h = planes.reshape(-1, 2, 1 << j)
        h[:, 0] += h[:, 1]
    rank = np.full(N, -1, dtype=np.int16)
    for r in range(5):
        rank[planes == (7**(4-r)-1)//6] = r
    assert rank.min() == 0 and rank[-1] == 4
    return rank

def flag_gamma(rank):
    nu = size-rank
    core = masks.copy()
    for j in range(16):
        bit = 1 << j
        ids = masks[(masks & bit) != 0]
        core[ids[rank[ids ^ bit] < rank[ids]]] ^= bit
    layers = [masks[(core == masks) & (nu == r)] for r in range(13)]
    pos = np.full(N, -1, dtype=np.int32)
    for ids in layers:
        pos[ids] = np.arange(len(ids))

    # EL-labeled flags in the complement order. Count isolated ascents,
    # forbidding an ascent at the final comparison (Theorem 4.9).
    # At most 16! flags from any mask: the label sequence determines the flag.
    G = np.zeros((N, 6), dtype=np.int64)
    G[0, 0] = 1
    for r, ids in enumerate(layers[1:], 1):
        total = np.zeros((len(ids), 16, 6), dtype=np.int64)
        descent = np.zeros_like(total)
        for j in range(16):
            bit = 1 << j
            rows = np.flatnonzero(ids & bit)
            u = ids[rows]
            v = core[u ^ bit]
            keep = ((u ^ v) & (bit-1)) == 0  # j is the minimum removed
            rows, v = rows[keep], v[keep]
            assert np.all(nu[v] == r-1) and np.all(pos[v] >= 0)
            if r == 1:
                total[rows, j, 0] = descent[rows, j, 0] = 1
                continue
            if j:
                d = lower[pos[v], j-1]
                total[rows, j] = descent[rows, j] = d
            if r >= 3 and j < 15:
                total[rows, j, 1:] += upper[pos[v], j+1, :-1]
        G[ids] = total.sum(axis=1)
        lower = total.cumsum(axis=1)
        upper = descent[:, ::-1].cumsum(axis=1)[:, ::-1]
    return layers, G

def verify_kernel_identity(layers, G):
    # Reconstruct the flag-derived H, then check every coefficient of QH-C.
    H = np.zeros((N, 13), dtype=object)
    H[0, 0] = 1
    for r, ids in enumerate(layers[1:], 1):
        d = (r-1)//2
        assert not G[ids, d+1:].any()
        basis = np.zeros((d+1, r), dtype=object)
        for k in range(d+1):
            m = r-1-2*k
            basis[k, k:k+m+1] = [comb(m, i) for i in range(m+1)]
        H[ids, :r] = G[ids, :d+1].astype(object) @ basis
    residual = H.copy()
    for r, ids in enumerate(layers):
        residual[ids, r] -= (-1)**r
    for k, ids in enumerate(layers[:-1]):
        w = max(1, k)
        sums = np.zeros((N, w), dtype=object)
        sums[ids] = H[ids, :w]
        for j in range(16):
            h = sums.reshape(-1, 2, 1 << j, w)
            h[:, 1] += h[:, 0]
        for r in range(k+1, 13):
            d = r-k
            target = layers[r]
            term = sums[target]
            if d % 2:
                term = -term
            p = residual[target]
            for i in range(d+1):
                p[:, i:i+w] += term
            residual[target] = p
    assert not residual.any()

target = masks[size >= 9]
assert all(any(((int(t) >> j) & 15).bit_count() >= 3 for j in (0, 4, 8, 12))
           for t in target)
transversals = [sum(1 << (4*i+j) for i, j in enumerate(p))
                for p in permutations(range(4))]

for a, b, expected in [(2, 3, 0), (2, 2, 8), (3, 3, 12)]:
    rank = plane_ranks(a, b)
    trans = [p for p in transversals if rank[p] == 3]
    assert len(trans) == expected
    layers, G = flag_gamma(rank)
    assert np.array_equal(np.sort(np.concatenate(layers[5:])), target)
    verify_kernel_identity(layers, G)
    print("grid", (a,b), "flags and QH=C agree on", sum(map(len, layers)),
          "cyclic masks;", len(target), "targets; full flag Gamma",
          tuple(map(int, G[-1])), flush=True)
    if not trans:
        baseline = G.copy()
        continue

    hits = np.zeros(N, dtype=np.int16)
    for p in trans:
        hits += (masks & p) == p
    for r in range(5, 13):
        ids = layers[r]
        h = hits[ids]
        diff = baseline[ids] - G[ids]
        positive = np.flatnonzero(h)
        if not len(positive):
            continue
        i = positive[0]
        common = np.all(h[i]*diff == h[:, None]*diff[i])
        integral = np.all(diff[i] % h[i] == 0)
        print("rank", r, "base Gamma minus grid Gamma per retained coplanar",
              "transversal:", tuple(map(int, diff[i]//h[i])) if common and integral
              else "not a common integer vector", "retained range", (int(h.min()), int(h.max())))
```
