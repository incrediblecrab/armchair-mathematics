```python
from collections import Counter
from functools import lru_cache
from itertools import product
import numpy as np

I = tuple(range(1, 9))
grid = range(-2, 3)

def E(r, s, u):
    h = (r, r, s, s)
    v = tuple(a + 8*k for a, k in zip(u, h)) + tuple(a + 4 - 8*k for a, k in zip(u, h))
    assert sum(v) == 36 and len({a % 8 for a in v}) == 8
    return v

def length(v):
    return sum(abs((v[j] - v[i]) // 8) for j in range(8) for i in range(j))

def maximal(v):
    return all(v[i] > v[i+1] for i in (0, 2, 4, 6))

def left(v, a, b):
    return tuple(c + (b-a) if (c-a) % 8 == 0 else
                 c - (b-a) if (c-b) % 8 == 0 else c for c in v)

@lru_cache(None)
def stripping(w):
    v, seq = list(w), []
    while tuple(v) != I:
        i = next(i for i in range(8) if v[i] > v[(i+1) % 8] + (8 if i == 7 else 0))
        j, k = (i+1) % 8, 8 if i == 7 else 0
        v[i], v[j] = v[j] + k, v[i] - k
        seq.append((i, j, k))
    assert len(seq) == length(w)
    return tuple(seq)

def below(V, w):
    # Greedy subword test, stripping right descents in the order for w.
    V = np.asarray(V, dtype=np.int64).reshape(-1, 8)
    U = V.T.copy(order="C")
    for i, j, k in stripping(w):
        a, b = U[i].copy(), U[j] + k
        U[i] = np.minimum(a, b)
        U[j] = np.maximum(a, b) - k
    return np.all(U == np.arange(1, 9)[:, None], axis=0)

@lru_cache(None)
def labels(L):
    a, g = zip(*((a, g) for a in I for g in range(1, 2*L + 1) if g % 8))
    return np.array(a), np.array(g)

def edges(v, w):
    L = len(stripping(w))
    a, g = labels(L)
    V = np.tile(v, (len(a), 1))
    pos = np.argsort(np.array(v) % 8)
    ix = np.arange(len(a))
    V[ix, pos[a % 8]] += g
    V[ix, pos[(a+g) % 8]] -= g
    # A product of at most L simple generators moves every integer by at most L.
    ix = ix[np.all(np.abs(V - np.array(I)) <= L, axis=1)]
    ix = ix[below(V[ix], w)]
    return [(int(a[i]), int(a[i]+g[i]), tuple(map(int, V[i]))) for i in ix]

@lru_cache(None)
def degree(v, w):
    return len(edges(v, w))

records, details = [], []
n_base_comparable = 0
for r, s in product(grid, repeat=2):
    w = E(r, s, (6, 5, 7, -8))
    L = length(w)
    assert maximal(w) and degree(w, w) == L
    for p in grid:
        x = E(p, p, (2, 1, 4, 3))
        u, v = left(x, 2, 3), left(x, 6, 7)
        z = left(v, 2, 3)
        assert z == left(u, 6, 7) and all(map(maximal, (x, u, v, z)))
        assert (length(u), length(v), length(z)) == (length(x)+1, length(x)+1, length(x)+2)
        bx, bu, bv, bz = below((x, u, v, z), w)
        n_base_comparable += int(bx)
        if not bz:
            continue
        assert bx and bu and bv
        qs = tuple(degree(t, w) - L for t in (x, u, v, z))
        assert min(qs) >= 0
        records.append(((p, r, s), length(x), L, qs))
        if qs[0] != 0:
            continue
        up = [(a, b, y) for a, b, y in edges(x, w) if length(y) > length(x)]
        assert len(up) == L - length(x)
        eligible, ineligible_pos = [], []
        for a, b, y in up:
            q = degree(y, w) - L
            assert q >= 0
            if maximal(y):
                eligible.append((a, b, q))
            elif q:
                ineligible_pos.append((a, b, q))
        details.append(((p, r, s), qs, len(up), eligible, ineligible_pos))

print("triples / X<=w / X<Z<=w:", 125, n_base_comparable, len(records))
print("p: (kept, zero base, positive Z, four-vertex signal)")
for p in grid:
    Q = [q for (pp, r, s), lx, L, q in records if pp == p]
    print(p, (len(Q), sum(q[0] == 0 for q in Q), sum(q[3] > 0 for q in Q),
              sum(q[:3] == (0, 0, 0) and q[3] > 0 for q in Q)))
print("base defect histogram:", sorted(Counter(q[0] for _, _, _, q in records).items()))
print("Z minus X defect histogram:", sorted(Counter(q[3]-q[0] for _, _, _, q in records).items()))
print("unshifted (parameters, base length, top length, defects X/s2X/s6X/Z):",
      [rec for rec in records if rec[0] == (0, 0, 0)])
if records:
    m = min(rec[3][0] for rec in records)
    print("minimum-base examples:", [rec for rec in records if rec[3][0] == m][:8])
print("zero bases by (#positive eligible, #positive ineligible):",
      sorted(Counter((sum(q > 0 for _, _, q in el), len(ip))
                     for _, _, _, el, ip in details).items()))
print("zero-base details (parameters, four defects, upward count, eligible labels+defects, ineligible positive labels+defects):")
for row in details:
    print(row)
```
