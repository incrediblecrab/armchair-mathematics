```python
import math
from collections import Counter
import numpy as np

# Polynomial basis (1, alpha, alpha^2, alpha^3), alpha^4 = alpha + 1.
def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & 16:
            x ^= 0x13
    return z

def fpow(x, n):
    z = 1
    for _ in range(n):
        z = mul(z, x)
    return z

F = range(16)
assert len({fpow(2, n) for n in range(15)}) == 15
outside = [x for x in F if fpow(x, 4) != x]
assert len(outside) == 12

def bits(x):
    return tuple((x >> i) & 1 for i in range(4))

def term(s, a, x):
    lo = bits(fpow(x, 3) ^ s)
    hi = bits(mul(a, fpow(x, 7)))
    return bits(x) + tuple(l + 2*h for l, h in zip(lo, hi))

Bs = [[term(0, a, x) for x in F for _ in range(2)] for a in F]
U = [[term(1, a, x) for x in F] for a in F]
V = [[term(2, a, x) for x in outside] for a in F]
G = (4,) * 8
axes = tuple(range(1, 9))

def initial(cap, dtype):
    d = np.zeros((cap + 1,) + G, dtype=dtype)
    d[(0,) * 9] = 1
    return d

def extend(d, terms, previous=0):
    for n, g in enumerate(terms, previous + 1):
        m = min(n, len(d) - 1)
        # roll materializes the pre-update layers, including for a zero term.
        d[1:m+1] += np.roll(d[:m], g, axis=axes)
    return d

def layer_totals(n, cap):
    return np.array([math.comb(n, j) for j in range(cap + 1)], dtype=np.uint64)

# Every B or R layer fits uint32; even the total number of indexed
# 36-subsequences of 60 terms fits int64.
assert math.comb(32, 16) < 2**32 and math.comb(60, 36) < 2**63
D = np.empty((16, 25, 4**8), dtype=np.uint32)
first_full, extension_bounds = [], []
for a, B in enumerate(Bs):
    assert all(sum(c) % 4 == 0 for c in zip(*B))
    D[a] = extend(initial(24, np.uint32), B).reshape(25, -1)
    assert np.array_equal(D[a].sum(axis=1), layer_totals(32, 24))
    minima = D[a].min(axis=1)
    full = np.flatnonzero(minima)
    first_full.append(int(full[0]) if full.size else None)
    extension_bounds.append(sum(int(m) * math.comb(28, j+4)
                                for j, m in enumerate(minima)))
print("first full deletion layer by a0:", first_full, flush=True)
print("lower bounds for arbitrary 28-term extensions by a0:", extension_bounds, flush=True)

earliest = Counter()
counts = np.empty((16, 16, 16), dtype=np.int64)
best_layers = None
best = math.comb(60, 36) + 1
for b in F:
    prefix = extend(initial(28, np.uint32), U[b])
    for c in F:
        r = extend(prefix.copy(), V[c], 16).reshape(29, -1)
        assert np.array_equal(r.sum(axis=1), layer_totals(28, 28))
        # Equal group sums for the deletion and addition; each pair of
        # indexed choices yields exactly one indexed length-36 subsequence.
        layers = np.einsum("ajv,jv->aj", D, r[4:], dtype=np.int64, optimize=False)
        totals = layers.sum(axis=1)
        counts[:, b, c] = totals
        assert np.all(totals >= extension_bounds)
        for a in F:
            pos = np.flatnonzero(layers[a])
            earliest[int(pos[0]) if pos.size else None] += 1
            if totals[a] < best:
                best = int(totals[a])
                best_layers = layers[a].tolist()
                best_abc = (a, b, c)
    if b in (0, 7, 15):
        print("completed a1 through", b, flush=True)

lo, hi = int(counts.min()), int(counts.max())
print("triples, zero coefficients, distinct coefficients:",
      counts.size, int(np.count_nonzero(counts == 0)), len(np.unique(counts)))
print("first positive matching layer histogram:", dict(earliest))
print("min, first attaining triple, multiplicity:", lo, best_abc, int((counts == lo).sum()))
print("max, one attaining triple, multiplicity:", hi,
      tuple(map(int, np.unravel_index(counts.argmax(), counts.shape))), int((counts == hi).sum()))
print("deletion-layer contributions at reported minimum:", best_layers)

a, b, c = best_abc
direct = extend(initial(36, np.uint64), Bs[a] + U[b] + V[c])
n4, n36 = (int(direct[(j,) + (0,) * 8]) for j in (4, 36))
assert n4 == 0 and n36 == lo
print("independent unsplit indexed DP at minimum: N4 =", n4, "N36 =", n36)
```
