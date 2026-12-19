```python
import itertools
from collections import Counter
import numpy as np

I = np.eye(4, dtype=np.int16)
J = np.zeros_like(I)
J[:2, 2:] = np.eye(2, dtype=np.int16)
J[2:, :2] = -J[:2, 2:]
V = np.array(list(itertools.product(range(3), repeat=4)), dtype=np.int16)
W = (V @ J @ V.T) % 3

# Enumerate symplectic similitude bases (a,b,c,d), modulo +/-I.
# Normalize the first nonzero entry of a to 1.
ab = []
for a in range(1, 81):
    if V[a, np.flatnonzero(V[a])[0]] != 1:
        continue
    ok = ((W[a] == 0) & V.any(axis=1) & (V != V[a]).any(axis=1)
          & (V != (-V[a]) % 3).any(axis=1))
    ab.extend((a, b) for b in np.flatnonzero(ok))
a0, b0 = np.array(ab).T
blocks = []
for mu in (1, 2):
    k, c = np.nonzero((W[a0] == mu) & (W[b0] == 0))
    a, b = a0[k], b0[k]
    k, d = np.nonzero((W[a] == 0) & (W[b] == mu) & (W[c] == 0))
    blocks.append(np.stack((V[a[k]], V[b[k]], V[c[k]], V[d]), axis=2))
G = np.concatenate(blocks)
powers = 3 ** np.arange(16, dtype=np.int64)

def key(M):
    M = M % 3
    c = M[..., :, 0]
    f = np.take_along_axis(c, (c != 0).argmax(axis=-1)[..., None], axis=-1)
    return ((M * f[..., None]) % 3).reshape(M.shape[:-2] + (16,)) @ powers

G = G[np.argsort(key(G))]
keys = key(G)
assert len(G) == 51840 and np.all(keys[1:] > keys[:-1])

def gid(M):
    k = key(M)
    i = np.searchsorted(keys, k)
    assert np.all(keys[i] == k)
    return i

ids = np.arange(len(G))
e = gid(I)
inv = (-J @ G.transpose(0, 2, 1) @ J) % 3  # inverse up to scalar
assert np.all(gid(G @ inv) == e)

def conj(x, y):
    return gid((G[y] @ G[x]) @ inv[y])

def embed(a, b, c, d):
    M = np.zeros_like(I)
    M[:2, :2] = [[a, b], [c, d]]
    det = (a*d - b*c) % 3
    assert det != 0
    M[2:, 2:] = det * np.array([[d, -c], [-b, a]])
    return gid(M)

r, f = embed(1, -1, 1, 1), embed(1, 0, 0, -1)
rot = [e]
for _ in range(3):
    rot.append(gid(G[rot[-1]] @ G[r]))
D = rot + [gid(G[i] @ G[f]) for i in rot]
assert len(set(D)) == 8 and gid(G[rot[-1]] @ G[r]) == e
assert gid(G[f] @ G[f]) == e and conj(r, f) == rot[-1]
dmin = np.minimum.reduce([conj(ids, d) for d in D])

def element_order(x):
    p = e
    for n in range(1, len(G) + 1):
        p = gid(G[p] @ G[x])
        if p == e:
            return n
    raise AssertionError("order not found")

def h_orbit(seed, generators):
    seen = np.zeros(len(G), dtype=bool)
    front = np.array([seed])
    seen[front] = True
    while front.size:
        nxt = np.unique(conj(front[:, None], generators[None, :]))
        front = nxt[~seen[nxt]]
        seen[front] = True
    return np.flatnonzero(seen)

fields = ("ordered", "row_ok", "row_ok_outside_cancels", "square_all",
          "square_row_ok", "multiple_H_orbits", "full_row_collision", "latin")
print("Counts use ordered (P,N); square_all includes row failures.", flush=True)
print("Count columns:", fields)
print("Matrix keys: row-major base 3, least significant digit first;",
      "first nonzero entry of first column normalized to 1.")
used = np.zeros(len(G), dtype=bool)
sg = (1, 1, 1, 1, -1, -1, -1, -1)
weights = tuple(a*b for a in sg for b in sg)
total = Counter()
class_count = mixed_count = 0
first_witness = True
for rep in ids:
    if used[rep]:
        continue
    C = np.unique(conj(rep, ids))
    assert not used[C].any()
    used[C] = True
    class_count += 1
    order = element_order(rep)
    if sum(order % p == 0 for p in (2, 3, 5)) < 2:
        continue
    mixed_count += 1
    labels, sizes = np.unique(dmin[C], return_counts=True)
    assert np.isin(sizes, [1, 2, 4, 8]).all()
    four = labels[sizes == 4]
    O = np.array([C[dmin[C] == h] for h in four], dtype=np.int64).reshape(-1, 4)
    S = O.ravel()
    T = np.empty((len(S), len(S)), dtype=np.int32)
    for k in range(0, len(S), 32):
        T[k:k+32] = conj(S[k:k+32, None], S[None, :])
    stats = Counter()
    best = None
    for i, j in itertools.combinations(range(len(O)), 2):
        ix = np.r_[4*i:4*i+4, 4*j:4*j+4]
        support = S[ix]
        B = T[np.ix_(ix, ix)]
        assert np.array_equal(B.diagonal(), support)
        row_ok = bool(np.all(np.diff(np.sort(B, axis=1), axis=1) != 0))
        stats["ordered"] += 2
        stats["row_ok"] += 2 * row_ok

        # All 64 terms, including outputs outside the support.
        square = Counter()
        for z, w in zip(B.flat, weights):
            square[int(z)] += w
        sup = set(support.tolist())
        outside = sum(abs(v) for z, v in square.items() if z not in sup)
        stats["row_ok_outside_cancels"] += 2 * (row_ok and outside == 0)
        for orientation in (1, -1):
            error = outside + sum(abs(square[int(z)] - orientation*s)
                                  for z, s in zip(support, sg))
            if row_ok and (best is None or error < best):
                best = error
            if error:
                continue
            stats["square_all"] += 1
            if not row_ok:
                continue
            stats["square_row_ok"] += 1
            left = sup.copy()
            parts = []
            while left:
                part = h_orbit(min(left), support)
                parts.append(part)
                left.difference_update(part.tolist())
            if len(parts) != 1:
                stats["multiple_H_orbits"] += 1
                print("Square hit, H-orbit sizes:", [len(p) for p in parts],
                      "signed orbit keys:", int(keys[four[i]]), int(keys[four[j]]), orientation)
                continue
            X = parts[0]
            row = conj(X[0], X)
            if len(np.unique(row)) != len(X):
                stats["full_row_collision"] += 1
                print("Square hit, |X| and row image:", len(X), len(np.unique(row)),
                      "signed orbit keys:", int(keys[four[i]]), int(keys[four[j]]), orientation)
                continue
            stats["latin"] += 1
            if first_witness:
                first_witness = False
                u = np.zeros(len(X), dtype=int)
                u[np.searchsorted(X, support)] = orientation * np.array(sg)
                print("WITNESS: ordered matrix keys", keys[X].tolist(),
                      "integer vector", u.tolist(), flush=True)
                check = np.zeros_like(u)
                for t, x in enumerate(X):
                    outputs = conj(x, X)
                    tabrow = np.searchsorted(X, outputs)
                    assert np.array_equal(X[tabrow], outputs)
                    assert len(np.unique(tabrow)) == len(X)
                    np.add.at(check, tabrow, u[t] * u)
                    print("table row", t, tabrow.tolist())
                assert u.any() and u.sum() == 0 and np.array_equal(check, u)
    assert stats["ordered"] == len(O) * (len(O)-1)
    assert stats["square_row_ok"] == sum(stats[k] for k in fields[-3:])
    total.update(stats)
    print("class key/order/size:", int(keys[rep]), order, len(C),
          "four-orbit count:", len(O), "counts:", tuple(stats[k] for k in fields),
          "min row-ok ||u^2-u||_1:", best, flush=True)
    print("four-orbit representative keys:", keys[four].tolist(), flush=True)
assert used.all()
print("FINAL: group size, classes, mixed classes:", len(G), class_count, mixed_count)
print("TOTAL:", dict((k, total[k]) for k in fields))
```
