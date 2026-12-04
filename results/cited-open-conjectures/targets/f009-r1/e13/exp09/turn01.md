```python
from itertools import combinations, product
from collections import Counter, defaultdict
from math import comb
import numpy as np

I = np.int64
W = np.array([w for w in product(range(2), repeat=5) if sum(w) != 3], dtype=I)
A = np.column_stack((np.ones(len(W), dtype=I), W))
r = [0, 4, 3, 2, 1]
q = [0, 3, 1, 4, 2]  # e_i -> e_(2i)
h = np.array([int(sum(w) in (0, 5)) for w in W], dtype=I)
k = np.zeros(len(W), dtype=I)
for j, w in enumerate(W):
    if sum(w) == 2:
        u, v = np.flatnonzero(w)
        k[j] = 1 if (u-v) % 5 in (1, 4) else -1

# One reflection obstruction can be tested independently of all heights.
f = np.array([2, 1, -1, -1, 1], dtype=I)
scores = W @ f
S = W[scores == max(scores)]
assert np.array_equal(f[r], f) and max(scores) == 3 and len(S) == 4
minor = (S[1:] - S[0])[:, [1, 2, 3]]
a, b, d = minor
assert abs(int(a @ np.cross(b, d))) == 1
print("Reflection-stable tetrahedron: f =", f.tolist(), "max =", int(max(scores)),
      "maximizing supports =", [np.flatnonzero(w).tolist() for w in S])
print("On the reflection lattice f*x = 2*x0 + 2*x1 - 2*x2.")

def primitive(D):
    D = np.unique(D, axis=0)
    D = D[np.any(D != 0, axis=1)]
    if not len(D):
        return D
    return np.unique(D // np.gcd.reduce(abs(D), axis=1)[:, None], axis=0)

# Integer Faddeev-LeVerrier on small binary matrices.
def det_adj(X):
    n = X.shape[1]
    eye = np.eye(n, dtype=I)
    B = np.broadcast_to(eye, X.shape)
    for j in range(1, n):
        B = X @ B
        tr = B.trace(axis1=1, axis2=2)
        assert np.all(tr % j == 0)
        B = B - (tr // j)[:, None, None] * eye
    adj = (-1)**(n-1) * B
    D = X @ adj
    det = D[:, 0, 0].copy()
    assert np.array_equal(D, det[:, None, None] * eye)
    return det, adj

def batches(n):
    rows = np.array(list(combinations(range(len(W)), n)), dtype=I)
    for j in range(0, len(rows), 1536):
        yield rows[j:j+1536]

# Enumerate the projection's supporting hyperplanes through 5 independent
# words, and both height-parameter coefficients of every possible upper facet.
vertical = []
for rows in batches(5):
    X = np.zeros((len(rows), 6, 6), dtype=I)
    X[:, :5] = A[rows]
    normals = det_adj(X)[1][:, :, -1]
    values = normals @ A.T
    vertical.extend((normals[np.all(values >= 0, axis=1)],
                     -normals[np.all(values <= 0, axis=1)]))
vertical = primitive(np.vstack(vertical))
planes = []
for rows in batches(6):
    det, adj = det_adj(A[rows])
    ok = det != 0
    rows, det, adj = rows[ok], det[ok], adj[ok]
    nh = (adj @ h[rows, None].reshape(-1, 6, 1))[:, :, 0]
    nc = (adj @ k[rows, None].reshape(-1, 6, 1))[:, :, 0]
    planes.append(np.column_stack((nh, nc, det)) * np.sign(det)[:, None])
planes = primitive(np.vstack(planes))

grids = []
for m in range(6):
    X = np.array(list(product(range(m+1), repeat=5)), dtype=I)
    B = np.column_stack((np.full(len(X), m, dtype=I), X))
    ok = np.all(B @ vertical.T >= 0, axis=1)
    X, B = X[ok], B[ok]
    grids.append((B, B[:, [0]+[1+i for i in q]],
                  np.all(X == X[:, :1], axis=1),
                  np.all(X == X[:, r], axis=1),
                  np.all(X == X[:, q], axis=1)))

den = []
for cycles, eta in [([1]*5, 1), ([5], 1), ([1,2,2], 1), ([1,4], -1)]:
    p = np.convolve([1,-1], [1,-eta])
    for ell in cycles:
        p = np.convolve(p, [1]+[0]*(ell-1)+[-1])
    den.append(p)

def mask(v):
    return sum(1 << int(i) for i in np.flatnonzero(v))

def audit(H, c, U):
    ix = np.r_[np.arange(len(W)), np.flatnonzero(h)]
    z = np.r_[H*h+c*k, -H*h[h != 0]]
    V, B = W[ix], A[ix]
    lookup = {(tuple(x), int(y)): j for j, (x, y) in enumerate(zip(V, z))}
    perm = [lookup[tuple(x[r]), int(y)] for x, y in zip(V, z)]
    fixed = mask(np.array(perm) == np.arange(len(V)))
    slacks = np.column_stack((B @ vertical.T,
                              B @ U[:, :6].T - z[:, None]*U[:, 6],
                              B[:, [0]+[1+i for i in q]] @ U[:, :6].T
                              + z[:, None]*U[:, 6]))
    assert np.min(slacks) >= 0
    cuts = {mask((s == 0) & (s[perm] == 0)) for s in slacks.T}
    faces = {(1 << len(V))-1}
    for cut in cuts:
        faces |= {F & cut for F in faces}
    # All listed vertices are extreme: each binary column is extreme in
    # projection, and we listed exactly its endpoints.
    required = [F for F in faces if F.bit_count() >= 3]
    bad = [F for F in required if not (F & fixed)]
    assert bad
    return len(required), len(bad), tuple(sorted(Counter(F.bit_count() for F in bad).items()))

summary = defaultdict(list)
mins = []
for H in range(1, 9):
    for c in range(1, H+1):
        U = np.column_stack((H*planes[:, :6] + c*planes[:, 6:12], planes[:, 12]))
        U = U[np.all(U[:, :6] @ A.T >= U[:, 6, None]*(H*h+c*k), axis=1)]
        U = primitive(U)
        signature = audit(H, c, U)
        summary[signature].append((H,c))
        counts = []
        for B, Bq, rot, ref, quart in grids:
            top = np.min((B @ U[:, :6].T) // U[:, 6], axis=1)
            bot = -np.min((Bq @ U[:, :6].T) // U[:, 6], axis=1)
            width = top-bot+1
            assert np.min(width) >= 0
            counts.append([width.sum(), width[rot].sum(), width[ref].sum(),
                           np.count_nonzero(quart & (bot <= 0) & (0 <= top))])
        N = np.array(counts)
        T = np.column_stack([np.convolve(N[:, j], den[j])[:6] for j in range(4)])
        mult20 = T @ np.array([[1,4,5,10], [1,4,5,-10],
                               [1,4,-5,0], [4,-4,0,0]], dtype=I).T
        assert np.all(mult20 % 20 == 0)
        mult = mult20 // 20
        mins.append(mult[2:].copy())
        if (H,c) in ((1,1),(2,1),(2,2)) or np.any(mult < 0):
            print("H,c", (H,c), "N rows m=0..5", N.tolist(),
                  "T rows", T.tolist(), "eta", mult[:,1].tolist())
print("Reflection audit (required, bad, bad by vertex count) -> parameters")
for sign, pars in summary.items():
    print(sign, pars)
print("36 parameter pairs: multiplicity minima by degree 2..5 and",
      "(trivial, quadratic, either quartic, four-dimensional):",
      np.min(mins, axis=0).tolist())
```
