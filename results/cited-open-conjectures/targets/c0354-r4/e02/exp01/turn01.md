```python
from fractions import Fraction
from itertools import product
from math import comb, prod
import numpy as np

n, p, q = 39, 3, 6

def factor(m, t):
    r = m - (m - t) % 2
    return (1 << (m - r)) * sum(comb(r, k) for k in range((r - t) // 2 + 1))

sizes = {x: factor(x, p) * factor(n - x, q) for x in range(p, n - q + 1)}
M = max(sizes.values())
splits = [x for x in sizes if sizes[x] == M and (x-p) % 2 == (n-x-q) % 2 == 0]
x = min(splits)
y = n - x
b = (x // 2, x - x // 2, y // 2, y - y // 2)
B = np.array(b, dtype=np.int16)
T = np.array(list(product(*(range(d + 1) for d in b))), dtype=np.int16)
W = np.array([prod(comb(d, int(k)) for d, k in zip(b, u)) for u in T], dtype=np.int64)
assert int(W.sum()) == 1 << n

def minima(L, R):
    d = L[:, None, :] + R[None, :, :] - B
    return (np.maximum(d, 0).sum(axis=2, dtype=np.int16),
            np.maximum(-d, 0).sum(axis=2, dtype=np.int16))

def conflicts(L, R):
    ones, zeros = minima(L, R)
    return (ones < p) | (zeros < q)

def tup(u):
    return tuple(map(int, u))

def weight_sum(w, mask):
    return int(w[mask].sum())

ones_quota, ones_cap = (x + p) // 2, (y - q) // 2
fail = ((T[:, :2].sum(axis=1) < ones_quota).astype(np.int8)
        + 2 * (T[:, 2:].sum(axis=1) > ones_cap))
d = 2*T - B
safe = (np.maximum(d, 0).sum(axis=1) >= p) & (np.maximum(-d, 0).sum(axis=1) >= q)
assert safe[fail == 0].all()
P, pw = T[fail == 0], W[fail == 0]
outside = safe & (fail != 0)
O, ow, cls = T[outside], W[outside], fail[outside]
assert int(pw.sum()) == M
print("M", M, "maximizing admissible splits", [(a, n-a) for a in splits],
      "blocks", b, "X ones >=", ones_quota, "Y ones <=", ones_cap,
      "old types", len(P), "self-compatible outsiders by class",
      [int((cls == c).sum()) for c in (1, 2, 3)])

N = np.empty((len(O), len(P)), dtype=bool)
for a in range(0, len(O), 64):
    N[a:a+64] = conflicts(O[a:a+64], P)

def costs(weights):
    out = np.empty(len(O), dtype=np.int64)
    for a in range(0, len(O), 64):
        out[a:a+64] = N[a:a+64] @ weights
    return out

nw = costs(pw)
print("outsiders with empty neighborhood", int((nw == 0).sum()))

def search(c, label):
    members = [int(i) for i in np.flatnonzero(cls == c)]
    if not members:
        return None
    # Enumeration is lexicographic; max and stable sort keep that order on ties.
    s = max(members, key=lambda i: (nw[i] == 0, Fraction(int(ow[i]), int(nw[i]) or 1)))
    compatible = ~conflicts(O[s:s+1], O)[0]
    compatible[s] = False
    extra = costs(pw * ~N[s])
    others = sorted(map(int, np.flatnonzero(compatible)),
                    key=lambda i: Fraction(int(ow[i]), 1 + int(extra[i])), reverse=True)
    pool = [s] + others[:19]
    k = len(pool)
    pair_bad = conflicts(O[pool], O[pool])
    assert not pair_bad.diagonal().any()

    masks = np.arange(1 << k, dtype=np.int32)
    neighbor_mask = np.zeros(len(P), dtype=np.int32)
    for j, i in enumerate(pool):
        neighbor_mask |= N[i].astype(np.int32) << j
    survive = np.zeros(1 << k, dtype=np.int64)
    np.add.at(survive, neighbor_mask, pw)
    added = np.zeros_like(survive)
    valid = np.ones(1 << k, dtype=bool)
    for j, i in enumerate(pool):
        h = 1 << j
        z = survive.reshape(-1, 2*h)
        z[:, h:] += z[:, :h]
        added[h:2*h] = added[:h] + ow[i]
        forbidden = sum(1 << t for t in range(j) if pair_bad[j, t])
        valid[h:2*h] = valid[:h] & ((masks[:h] & forbidden) == 0)
    assert survive[-1] == M
    # The complement of a selection contains precisely the masks of surviving old types
    # as submasks. Exclude the empty selection before maximizing.
    gain = added + survive[::-1] - M
    valid[0] = False
    gain[~valid] = -(1 << 60)
    best = int(gain.argmax())
    chosen = [i for j, i in enumerate(pool) if best & (1 << j)]
    deleted = N[chosen].any(axis=0)
    A, D = int(ow[chosen].sum()), weight_sum(pw, deleted)
    U = [tup(O[i]) for i in chosen]
    assert A - D == int(gain[best])
    kept = np.concatenate((P[~deleted], O[chosen]))
    lo1, lo0 = n, n
    for a in range(0, len(kept), 64):
        ones, zeros = minima(kept[a:a+64], kept)
        lo1, lo0 = min(lo1, int(ones.min())), min(lo0, int(zeros.min()))
    assert lo1 >= p and lo0 >= q
    multi = valid & ((masks & (masks - 1)) != 0)
    print(label, "seed", tup(O[s]), "seed (added,deleted)", (int(ow[s]), int(nw[s])),
          "pool size", k, "compatible nonempty selections", int(valid.sum()),
          "profitable", int((gain > 0).sum()),
          "best gain using >=2 types", int(gain[multi].max()) if multi.any() else None)
    print("  best U", U, "added", A, "deleted", D, "gain", A-D, "family size", M+A-D,
          "minimum common (ones,zeros)", (lo1, lo0),
          "deletion cost saved by overlap", int(nw[chosen].sum()) - D)
    return A-D, label, U, A, D

results = [search(c, label) for c, label in
           [(1, "ones quota only"), (2, "zeros quota only"), (3, "both quotas")]]
print("overall best (gain, pool, U, added, deleted)",
      max((r for r in results if r is not None), key=lambda r: r[0]))
```
