```python
from functools import cache
from hashlib import sha256
import gzip
import json
import tempfile

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

n = 12
chords = [(i, j) for i in range(n) for j in range(i + 2, n)
          if (i, j) != (0, n - 1)]
bit = {e: 1 << h for h, e in enumerate(chords)}

@cache
def triangulate(i, j):
    if j - i < 2:
        return (0,)
    return tuple(
        a | b | bit.get((i, k), 0) | bit.get((k, j), 0)
        for k in range(i + 1, j)
        for a in triangulate(i, k) for b in triangulate(k, j)
    )

masks = sorted(triangulate(0, 11))
assert len(masks) == len(set(masks)) == 16796
assert all(t.bit_count() == 9 for t in masks)
T = np.array(masks, dtype=np.uint64)
A = T[(T & bit[1, 11]) != 0]
B = T[(T & bit[0, 10]) != 0]
assert len(A) == len(B) == 4862

def crosses(e, f):
    a, b = e
    c, d = f
    return a < c < b < d or c < a < d < b

def meets_every(U, V):
    out = np.empty(len(U), dtype=bool)
    for i in range(0, len(U), 128):
        s = slice(i, i + 128)
        out[s] = ((U[s, None] & V[None, :]) != 0).all(axis=1)
    return out

AB = np.empty((len(A), len(B)), dtype=bool)
for i in range(0, len(A), 128):
    AB[i:i+128] = (A[i:i+128, None] & B[None, :]) == 0

def matching_and_cover(D):
    mate = maximum_bipartite_matching(csr_matrix(D), perm_type="column")
    u = np.flatnonzero(mate >= 0)
    v = mate[u]
    assert len(set(v.tolist())) == len(u) and D[u, v].all()
    inverse = np.full(D.shape[1], -1, dtype=int)
    inverse[v] = u

    left = mate < 0
    right = np.zeros(D.shape[1], dtype=bool)
    frontier = np.flatnonzero(left)
    while frontier.size:
        new = np.flatnonzero(D[frontier].any(axis=0) & ~right)
        right[new] = True
        reached = inverse[new]
        assert (reached >= 0).all()
        frontier = reached[~left[reached]]
        left[frontier] = True

    cover_a, cover_b = ~left, right
    assert cover_a.sum() + cover_b.sum() == len(u)
    assert not D[np.ix_(~cover_a, ~cover_b)].any()
    return u, v, cover_a, cover_b

digest = sha256()
rows = []
print("k extra |X| |A'| |B'| matching=cover optimum deficit", flush=True)
with tempfile.NamedTemporaryFile(prefix="kalai12-root-", suffix=".jsonl.gz",
                                 delete=False) as raw:
    path = raw.name
    with gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as cert:
        for k in (2, 3, 4, 5):
            base = ((0, k), (k, 11))
            extras = [e for e in chords if e not in base
                      and min(e[1]-e[0], n-e[1]+e[0]) in (2, 3)
                      and not any(crosses(e, f) for f in base)]
            for d in [None, *extras]:
                p = bit[base[0]] | bit[base[1]] | (bit[d] if d else 0)
                X = T[(T & p) == p]
                assert len(X)
                ia, ib = meets_every(A, X), meets_every(B, X)
                assert np.array_equal(ia, (A & p) != 0)
                assert np.array_equal(ib, (B & p) != 0)
                U, V = A[ia], B[ib]
                D = AB[np.ix_(ia, ib)]
                u, v, ca, cb = matching_and_cover(D)
                assert ((U[u] & V[v]) == 0).all()
                F = np.sort(np.concatenate((X, U[~ca], V[~cb])))
                opt = len(X) + len(U) + len(V) - len(u)
                assert len(F) == len(np.unique(F)) == opt
                assert meets_every(F, F).all()

                record = dict(k=k, extra=d, X_size=len(X),
                              eligible_sizes=[len(U), len(V)],
                              matching=list(zip(U[u].tolist(), V[v].tolist())),
                              cover_A=U[ca].tolist(), cover_B=V[cb].tolist(),
                              selected=F.tolist())
                line = (json.dumps(record, separators=(",", ":")) + "\n").encode()
                cert.write(line)
                digest.update(line)
                rows.append((k, d, opt))
                print(k, d, len(X), len(U), len(V), len(u), opt, 4862-opt,
                      flush=True)

for k in (2, 3, 4, 5):
    group = [(d, s) for j, d, s in rows if j == k]
    best = max(s for d, s in group)
    print("apex", k, "cases", len(group), "bare", group[0][1],
          "best", best, "all best extras", [d for d, s in group if s == best])
print("total cases", len(rows), "global optimum", max(s for _, _, s in rows))
print("certificate", path, "uncompressed SHA-256", digest.hexdigest())
```
