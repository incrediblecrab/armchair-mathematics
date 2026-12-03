```python
import numpy as np
from collections import defaultdict
from fractions import Fraction

# Bit x of a table is 1 iff f(x)=+1. D_m = 2^m R.
D = np.zeros(2, dtype=np.int32)
for m in range(1, 5):
    N = 1 << m
    t = np.arange(1 << N, dtype=np.int32)
    x = np.arange(N, dtype=np.int32)
    bits = (t[:, None] >> x) & 1
    chars = np.array([[1 - 2*((int(y) & s).bit_count() % 2)
                       for s in range(N)] for y in x], dtype=np.int32)
    W = bits @ chars  # for nonempty s, 2*W[t,s] is the raw Walsh coefficient
    lin = W[:, [1 << i for i in range(m)]]
    rest = []
    best = np.full(len(t), m*N, dtype=np.int32)
    for i in range(m):
        idx = x[(x & (1 << i)) == 0]
        weights = 1 << np.arange(N//2, dtype=np.int32)
        a, b = bits[:, idx] @ weights, bits[:, idx + (1 << i)] @ weights
        rest.append((a, b))
        best = np.minimum(best, N*(lin[:, i] > 0) + D[a] + D[b])
    D = np.where(lin.sum(axis=1) > 0, best, 0)
    assert 0 <= D.min() and D.max() <= m*N

deg = np.zeros(len(t), dtype=np.int32)
for s in range(1, 16):
    deg = np.maximum(deg, s.bit_count() * (W[:, s] != 0))
level = lambda k: W[:, [s for s in range(16) if s.bit_count() == k]]
ids = {k: np.unique(level(k), axis=0, return_inverse=True)[1].reshape(-1)
       for k in (1, 2)}
groups = defaultdict(list)
cub = level(3)
for u in t[deg <= 3]:
    groups[tuple(cub[u])].append(u)

# With fifth-coordinate restrictions a,b, the coefficients without that
# coordinate are half-sums, and those with it are half-differences.
hist = np.zeros((4, 161), dtype=np.int64)
record = [-1]*4
witness = [None]*4
pop = W[:, 0]
lin_sum = lin.sum(axis=1)
for g in groups.values():
    v = np.array(g, dtype=np.int32)
    b = v[None, :]
    for start in range(0, len(v), 128):
        a = v[start:start+128, None]
        diff = pop[a] - pop[b]
        best = 32*(diff > 0) + D[a] + D[b]
        for i, (r0, r1) in enumerate(rest):
            z = (32*(lin[a, i] + lin[b, i] > 0)
                 + D[r0[a] | (r0[b] << 8)] + D[r1[a] | (r1[b] << 8)])
            best = np.minimum(best, z)
        best[lin_sum[a] + lin_sum[b] + diff <= 0] = 0

        d = np.full(best.shape, 3, dtype=np.int32)
        for k in (2, 1):
            d[(deg[a] <= k) & (deg[b] <= k) & (ids[k][a] == ids[k][b])] = k
        d[(deg[a] == 0) & (a == b)] = 0
        hist += np.bincount((161*d + best).ravel(), minlength=4*161).reshape(4, 161)
        for k in (1, 2, 3):
            vals = best[d == k]
            if vals.size and vals.max() > record[k]:
                record[k] = int(vals.max())
                i, j = np.argwhere((d == k) & (best == record[k]))[0]
                witness[k] = int(a[i, 0]) | (int(b[0, j]) << 16)

assert hist.sum() == sum(len(g)**2 for g in groups.values())
assert hist[0, 0] == 2 and hist[0].sum() == 2
print("four-bit slices:", sum(map(len, groups.values())), "cubic signatures:", len(groups))
print("five-bit tables by degree:", hist.sum(axis=1).tolist())
for k in (1, 2, 3):
    print("degree", k, "max R", Fraction(record[k], 32),
          "max R/deg", Fraction(record[k], 32*k),
          "maximizers", hist[k, record[k]], "witness", f"0x{witness[k]:08x}")
```
