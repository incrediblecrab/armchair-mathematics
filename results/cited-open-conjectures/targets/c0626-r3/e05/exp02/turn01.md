```python
import os
for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[var] = "1"

import numpy as np
from math import comb

P = [(i, j) for i in range(3) for j in range(3) if j != i]
M = [(i, j) for i in range(3) for j in range(3) if j != (i + 1) % 3]
grid = np.indices((9,) * 6, dtype=np.int8).reshape(6, -1)
size = grid.sum(axis=0, dtype=np.int16)
pc = grid[:, size == 42].T.copy()
mc = grid[:, size == 43].T.copy()
assert (len(pc), len(mc)) == (462, 252)
choose = np.array([[comb(c, x) for x in range(9)] for c in range(9)],
                  dtype=np.int64)
print("Arc orders:", P, M, flush=True)

def table(edges, caps, s):
    x = grid[:, size == s]
    # The third row and column margins are determined by s and the first two.
    h = np.zeros(x.shape[1], dtype=np.int32)
    for axis, value in ((0, 0), (0, 1), (1, 0), (1, 1)):
        cells = [k for k, edge in enumerate(edges) if edge[axis] == value]
        h = 9*h + x[cells].sum(axis=0, dtype=np.int32) % 9
    perm = np.argsort(h)
    h = h[perm]
    starts = np.r_[0, 1 + np.flatnonzero(h[1:] != h[:-1])]
    keys = h[starts]
    w = [choose[:, row].copy(order="C") for row in x[:, perm]]
    f = np.zeros((len(caps), 9**4), dtype=np.int64)
    for k, c in enumerate(caps):
        z = w[0][c[0]] * w[1][c[1]]
        for j in range(2, 6):
            z *= w[j][c[j]]
        f[k, keys] = np.add.reduceat(z, starts)
    assert np.all(f.sum(axis=1) == comb(int(caps[0].sum()), s))
    if s == 9:
        assert not f[:, 0].any()
    return f

def exact_dot(a, b):
    common = a.any(axis=0) & b.any(axis=0)
    a, b = a[:, common], b[:, common]
    out = np.zeros((a.shape[0], b.shape[0]), dtype=object)
    if not common.any():
        return out
    # Every digit product and every partial dot sum is an exactly
    # representable integer in binary64; recombine with Python integers.
    bits = 20
    mask = (1 << bits) - 1
    assert a.shape[1] * mask**2 < 2**53
    def digits(t):
        return [(k, np.ascontiguousarray((t >> k) & mask, dtype=np.float64))
                for k in range(0, int(t.max()).bit_length(), bits)]
    bd = digits(b)
    for i, u in digits(a):
        for j, v in bd:
            d = (u @ v.T).astype(np.int64).astype(object)
            out += d * (1 << (i+j))
    for i, j in ((0, 0), (a.shape[0]-1, b.shape[0]-1)):
        assert out[i, j] == sum(int(x)*int(y) for x, y in zip(a[i], b[j]))
    return out

# A zero sum requires equal unsigned margins. Summing its row margins
# gives s == 45-s (mod 9), so these are all capacity-feasible splits.
parts = []
total = np.zeros((len(pc), len(mc)), dtype=object)
for s in (9, 18, 27, 36):
    part = exact_dot(table(P, pc, s), table(M, mc, 45-s))
    parts.append(part)
    total += part
    print("split", (s, 45-s), "pairs hit", np.count_nonzero(part),
          "split min/max", (part.min(), part.max()),
          "cumulative misses", np.count_nonzero(total == 0), flush=True)

print("pairs", total.size, "N9=0 for all; N45=0 pairs", np.count_nonzero(total == 0))
for name, val in (("minimum", total.min()), ("maximum", total.max())):
    idx = np.argwhere(total == val)
    i, j = idx[0]
    print(name, val, "attained by", len(idx), "pairs; first P, M",
          pc[i].tolist(), mc[j].tolist(), "split counts", [t[i, j] for t in parts])
```
