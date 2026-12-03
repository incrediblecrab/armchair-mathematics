```python
import numpy as np
from collections import defaultdict, Counter

# Bit j is 1 iff the function is -1 at the binary expansion of j.
pop = np.array([i.bit_count() for i in range(65536)], dtype=np.int16)

def restrict(t, k, q, b):
    r = np.zeros_like(t)
    for j in range(1 << (k - 1)):
        p = ((j >> q) << (q + 1)) | (b << q) | (j % (1 << q))
        r |= ((t >> p) & 1) << j
    return r

def walsh(t, k, s):
    if s == 0:
        return (1 << k) - 2 * pop[t]
    neg = sum(1 << j for j in range(1 << k) if (s & j).bit_count() % 2)
    return 2 * (2 * pop[t & neg] - pop[t])

# Costs are integers in units of 2^-k. F permits free zero-singleton
# queries; R additionally tests the rule forbidding such queries.
F = R = np.zeros(2, dtype=np.int16)
for k in range(1, 5):
    t = np.arange(1 << (1 << k), dtype=np.int32)
    stop = np.ones(t.shape, dtype=bool)
    nf = np.full(t.shape, 1000, dtype=np.int16)
    nr = nf.copy()
    cuts = []
    for q in range(k):
        a, b = (restrict(t, k, q, v) for v in (0, 1))
        cuts.append((a, b))
        nz = pop[a] != pop[b]
        stop &= ~nz
        nf = np.minimum(nf, F[a] + F[b] + (1 << k) * nz)
        nr = np.minimum(nr, np.where(nz, R[a] + R[b] + (1 << k), 1000))
    F, R = np.where(stop, 0, nf), np.where(stop, 0, nr)

W = np.stack([walsh(t, 4, s) for s in range(16)])
buckets = defaultdict(list)
for h in np.flatnonzero(W[15] == 0):
    buckets[tuple(W[[7, 11, 13, 14], h])].append(int(h))

counts = Counter()
best = {}
def record(mode, d, cost, valid, hs):
    m = int(cost[valid].max())
    key = mode, d
    if key not in best or m >= best[key][0]:
        winners = valid & (cost == m)
        i, j = np.argwhere(winners)[0]
        table = hs[i].item() | (hs[j].item() << 16)
        nwin = int(winners.sum())
        if key in best and m == best[key][0]:
            table = min(table, best[key][1])
            nwin += best[key][2]
        best[key] = (m, table, nwin)

for group in buckets.values():
    hs = np.array(group, dtype=np.int32)
    A, B = hs[:, None], hs[None, :]
    shape = (len(hs), len(hs))
    nz = pop[A] != pop[B]
    stop = ~nz
    f = F[A] + F[B] + 32 * nz
    r = np.where(nz, R[A] + R[B] + 32, 1000)
    for q, (v0, v1) in enumerate(cuts):
        c0 = v0[A] | (v0[B] << 8)
        c1 = v1[A] | (v1[B] << 8)
        nz = W[1 << q, A] + W[1 << q, B] != 0
        stop &= ~nz
        f = np.minimum(f, F[c0] + F[c1] + 32 * nz)
        r = np.minimum(r, np.where(nz, R[c0] + R[c1] + 32, 1000))
    f[stop] = r[stop] = 0

    deg = np.zeros(shape, dtype=np.int8)
    for s in range(16):
        u, v = W[s, A], W[s, B]
        deg = np.maximum(deg, np.where(u + v != 0, s.bit_count(), 0))
        deg = np.maximum(deg, np.where(u != v, s.bit_count() + 1, 0))
    assert np.all(deg <= 3)
    for d in np.unique(deg):
        valid = deg == d
        counts[int(d)] += int(valid.sum())
        record("free", int(d), f, valid, hs)
        record("restricted", int(d), r, valid, hs)

print("quartic-zero halves, cubic buckets, ordered pairs:",
      sum(map(len, buckets.values())), len(buckets), sum(counts.values()))
for d in sorted(counts):
    print("degree", d, "tables", counts[d])
    for mode in ("free", "restricted"):
        m, h, num = best[mode, d]
        print(mode, "max T =", f"{m}/32", "table =", f"0x{h:08x}", "attainers =", num)
```
