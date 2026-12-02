```python
import numpy as np
from collections import Counter

# Encode a+b*w as a+3*b, where w^2=-1 over F_3.
def enc(a, b):
    return a % 3 + 3 * (b % 3)

add = np.array([[enc(i%3+j%3, i//3+j//3) for j in range(9)]
                for i in range(9)], dtype="B")
mul = np.array([[enc((i%3)*(j%3)-(i//3)*(j//3),
                     (i%3)*(j//3)+(i//3)*(j%3)) for j in range(9)]
                for i in range(9)], dtype="B")
neg = np.array([enc(-(i%3), -(i//3)) for i in range(9)], dtype="B")
sub = add[:, neg]
inv = np.array([0] + [list(mul[i]).index(1) for i in range(1, 9)], dtype="B")

def equations(interior):
    # P = L(h2) U(h3) ... L(h8) U(h9), entries p,b,c,d.
    n = len(interior)
    p, b, c, d = [np.zeros((n, 9), dtype="B") for _ in range(4)]
    p[:, 0] = d[:, 0] = 1
    for j, h in enumerate(interior.T):
        updates = ((p, b), (c, d)) if j % 2 == 0 else ((b, p), (d, c))
        for dest, src in updates:
            dest[:, 1:] = add[dest[:, 1:], mul[h[:, None], src[:, :-1]]]
    # For A=U(x) P L(y), a-d = p-d + xt*c + yt*b + zt^2*d.
    return np.stack((c[:, 1:8:2], b[:, 1:8:2], d[:, 0:8:2],
                     sub[d[:, 2:9:2], p[:, 2:9:2]]), axis=2)

def classify(S):
    G = S.copy()
    rank = np.zeros(len(G), dtype=int)
    rows = np.arange(4)[None, :]
    for j in range(3):
        eligible = (rows >= rank[:, None]) & (G[:, :, j] != 0)
        ids = np.flatnonzero(eligible.any(axis=1))
        if not len(ids):
            continue
        r = rank[ids]
        pivot = eligible[ids].argmax(axis=1)
        tmp = G[ids, r].copy()
        G[ids, r] = G[ids, pivot]
        G[ids, pivot] = tmp
        unit = mul[inv[G[ids, r, j]][:, None], G[ids, r]]
        factors = G[ids, :, j].copy()
        factors[rows <= r[:, None]] = 0
        G[ids] = sub[G[ids], mul[factors[:, :, None], unit[:, None, :]]]
        rank[ids] += 1
    bottom = rows >= rank[:, None]
    assert not np.any(G[:, :, :3][bottom])
    consistent = ~np.any(bottom & (G[:, :, 3] != 0), axis=1)
    return rank, consistent

def replay(W):
    # Independent graph certificate: no shear matrices used here.
    L = np.zeros((len(W), 17), dtype="B")
    R = np.zeros_like(L)
    vertices = []
    for j, h in enumerate(np.concatenate((W, neg[W]), axis=1).T):
        moving, fixed = (L, R) if j % 2 == 0 else (R, L)
        vertices.append(fixed.copy())
        moving[:, 0] = add[moving[:, 0], h]
        for i in range(2, 17):
            rhs = (mul[R[:, 0], L[:, i-2]] if i % 4 in (2, 3)
                   else mul[L[:, 0], R[:, i-2]])
            moving[:, i] = sub[rhs, fixed[:, i]]
            if j % 2 == 0 and i == 2:
                L[:, 1] = L[:, 2]
    assert not L.any() and not R.any()
    for j, v in enumerate(vertices):
        nxt = vertices[(j+1) % 20]
        l, r = (nxt, v) if j % 2 == 0 else (v, nxt)
        assert np.all(l[:, 1] == l[:, 2]) and not r[:, 1].any()
        for i in range(2, 17):
            rhs = (mul[r[:, 0], l[:, i-2]] if i % 4 in (2, 3)
                   else mul[l[:, 0], r[:, i-2]])
            assert np.array_equal(add[l[:, i], r[:, i]], rhs)
        for k in range(j % 2, j, 2):
            assert np.all(np.any(v != vertices[k], axis=1))
    return [int(v[0, 0]) for v in vertices]

tail = 1 + np.indices((8,)*5, dtype="B").reshape(5, -1).T
hist = Counter()
verified = 0
best = None

def preference(w):
    return (sum(v != 1 for v in w), sum(v > 2 for v in w), w)

for h4 in range(1, 9):
    interior = np.column_stack((np.ones((len(tail), 2), dtype="B"),
                                np.full(len(tail), h4, dtype="B"), tail))
    S = equations(interior)
    rank, consistent = classify(S)
    ids = np.flatnonzero(consistent)
    F = S[ids]
    counts = np.zeros(len(S), dtype=int)
    hits = []
    for x in range(1, 9):
        coef = add[F[:, :, 1], mul[x, F[:, :, 2]]]
        rhs = sub[F[:, :, 3], mul[x, F[:, :, 0]]]
        for y in range(1, 9):
            js = ids[np.all(mul[y, coef] == rhs, axis=1)]
            if len(js):
                counts[js] += 1
                hits.append(np.column_stack((np.full(len(js), x, dtype="B"),
                                             interior[js],
                                             np.full(len(js), y, dtype="B"))))
    keys, freq = np.unique(np.column_stack((rank, consistent, counts)),
                           axis=0, return_counts=True)
    for key, f in zip(keys, freq):
        hist[tuple(map(int, key))] += int(f)
    if hits:
        W = np.concatenate(hits)
        assert len(W) == counts.sum()
        for start in range(0, len(W), 512):
            replay(W[start:start+512])
        verified += len(W)
        candidate = min(W.tolist(), key=preference)
        if best is None or preference(candidate) < preference(best):
            best = candidate

assert sum(hist.values()) == 8**6
assert sum(key[2]*v for key, v in hist.items()) == verified
print("rank consistent(0/1) nonzero_endpoint_pairs : interiors")
for key, freq in sorted(hist.items()):
    print(*key, ":", freq)
print("interiors with hits:", sum(v for (_, _, n), v in hist.items() if n))
print("normalized first halves independently verified by (1):", verified)
if best is not None:
    W = np.array([best], dtype="B")
    H = 1
    for v in best:
        H = int(mul[H, v])
    print("first half:", best, "second half:", neg[W][0].tolist(), "H:", H)
    print("rows [x coefficient,y coefficient,z coefficient | rhs]:",
          equations(W[:, 1:-1])[0].tolist())
    print("cyclic vertex colors, starting at right zero:", replay(W))
    print("per witness: final edge zero, 20 distinct tagged vertices,"
          " 300 cyclic coordinate equalities verified")
```
