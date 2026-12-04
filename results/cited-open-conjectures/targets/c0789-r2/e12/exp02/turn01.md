```python
import numpy as np
from collections import Counter, defaultdict
from math import gcd

p = 19
t = np.arange(1, p)
powers = p ** np.arange(4)

# Coordinates are (Re x, Im x, Re y, Im y). Each Hall direction has
# a two-vector basis and two linear forms whose common kernel is that direction.
basis, forms = [], []
for r in range(p):
    for q in range(1, p):
        basis.append([[1, 0, r, q], [0, 1, -q, r]])
        forms.append([[-r, q, 1, 0], [-q, -r, 0, 1]])
for w in range(p):
    basis.append([[1, w, 0, 0], [0, 0, 1, w]])
    forms.append([[-w, 1, 0, 0], [0, 0, -w, 1]])
basis.append([[0, 1, 0, 0], [0, 0, 0, 1]])
forms.append([[1, 0, 0, 0], [0, 0, 1, 0]])
B = np.array(basis) % p
N = np.array(forms) % p
BT = B.transpose(0, 2, 1)
nd = len(B)
assert nd == 362 and not np.any((N @ BT) % p)

uv = np.array([(u, v) for u in range(p) for v in range(p) if u or v])
codes = ((uv @ B) % p) @ powers
assert np.array_equal(np.sort(codes.ravel()), np.arange(1, p**4))
direction = np.full(p**4, -1, dtype=int)
direction[codes] = np.arange(nd)[:, None]

# For target line X0 + B[d]^T z and other line Xh + direction e,
# solve N[e] B[d]^T z = N[e](Xh-X0). Equal directions meet at infinity.
M = (N[None, :] @ BT[:, None]) % p
det = (M[..., 0, 0]*M[..., 1, 1] - M[..., 0, 1]*M[..., 1, 0]) % p
diag = np.eye(nd, dtype=bool)
assert np.array_equal(det == 0, diag)
adj = np.empty_like(M)
adj[..., 0, 0], adj[..., 1, 1] = M[..., 1, 1], M[..., 0, 0]
adj[..., 0, 1], adj[..., 1, 0] = -M[..., 0, 1], -M[..., 1, 0]
inv = np.array([0] + [pow(x, -1, p) for x in range(1, p)])
R = ((adj * inv[det][..., None, None]) @ N[None, :]) % p
assert np.all(((R @ BT[:, None]) % p)[~diag] == np.eye(2, dtype=int))
assert not np.any((R @ BT[None, :]) % p)

matchings = []
for c in range(1, p):
    for e in range(1, 18):
        if gcd(e, 18) == 1:
            perm = np.array([c * pow(i, e, p) % p - 1 for i in range(1, p)])
            assert np.array_equal(np.sort(perm), np.arange(18))
            matchings.append((c, e, perm))
assert len(matchings) == 108

# Fix the join with labels (1,2), i.e. (0,1) in these arrays.
# Each eligible join must meet it away from both base lines.
h, l = np.array([(i, j) for i in range(18) for j in range(18)
                 if i != j and i != 0 and j != 1 and (i, j) != (1, 0)]).T
assert len(h) == 272

hist = Counter()
by_zero = defaultdict(Counter)
survivors = []
best = None
for a in range(p):
    f = a*t**2
    X = np.column_stack((t, f, -f, t)) % p
    for b in range(p):
        g = b*t**3
        Y = np.column_stack((t, g, 1-g, t)) % p
        dirs = direction[((Y[None, :, :] - X[:, None, :]) % p) @ powers]
        assert np.all(dirs >= 0)
        intersections = []
        for d in dirs[0]:
            z = np.einsum('ijrc,ic->ijr', R[d, dirs], X-X[0]) % p
            ids = z[..., 0] + p*z[..., 1]
            ids[dirs == d] = p*p
            intersections.append(ids)
        for c, e, perm in matchings:
            hits = intersections[perm[1]][h, perm[l]]
            assert not np.any(hits == 0)  # X[0] cannot be an off-base intersection
            n = len(np.unique(hits))
            hist[n] += 1
            by_zero[a == 0, b == 0][n] += 1
            if n <= 16:
                survivors.append((a, b, c, e))
            if best is None or n < best[0]:
                best = (n, (a, b, c, e), int(dirs[0, perm[1]]))
                _, first = np.unique(hits, return_index=True)
                witness = [(int(h[k]+1), int(l[k]+1), int(hits[k]))
                           for k in sorted(first)[:17]]

assert sum(hist.values()) == 38988
print("choices, survivors of 16-point bound:", sum(hist.values()), len(survivors))
print("forced off-base points on join (1,2):", sorted(hist.items()))
for key, counts in sorted(by_zero.items()):
    print("(a==0,b==0), choices, minimum, maximum:", key, sum(counts.values()),
          min(counts), max(counts))
print("minimum, (a,b,c,e), target direction index:", best)
print("distinct-intersection witness (h,l,point ID) for minimum:", witness)
print("first surviving parameters:", survivors[:20])
```
