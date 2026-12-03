```python
import numpy as np
from collections import Counter

# Paper numbering: chain 1-2-3-4-5-6-7, with 8 attached to 3.
C = 2 * np.eye(8, dtype=int)
for i, j in [(i, i+1) for i in range(6)] + [(2, 7)]:
    C[i, j] = C[j, i] = -1
theta = (2, 4, 6, 5, 4, 3, 2, 3)
J = [0, 1, 2, 3, 4, 5, 7]
assert list(C @ theta) == [0, 0, 0, 0, 0, 0, 1, 0]

# BFS gives a shortest word u carrying theta to each root.
roots, ix, word, parent = [theta], {theta: 0}, [()], [None]
for h, mu in enumerate(roots):
    for i, k in enumerate(C @ mu):
        v = list(mu)
        v[i] -= int(k)
        v = tuple(v)
        if v not in ix:
            ix[v] = len(roots)
            roots.append(v)
            word.append((i,) + word[h])
            parent.append((i, h))

R = np.array(roots)
G = R @ C @ R.T
pos = (R >= 0).all(axis=1)
P = np.flatnonzero(pos)
B = np.array([ix[tuple(v)] for v in np.eye(8, dtype=int)])
assert len(R) == 240 and len(P) == 120 and (G.diagonal() == 2).all()

def reflection(a):
    return [ix[tuple(v)] for v in R - G[:, a, None] * R[a]]

T = np.array([reflection(a) for a in P], dtype=np.int16)
S = T[np.searchsorted(P, B)]
identity = np.arange(240, dtype=np.int16)

# Append right ascents in J until the longest parabolic element is reached.
pJ, tail = identity.copy(), ()
while True:
    i = next((i for i in J if pos[pJ[B[i]]]), None)
    if i is None:
        break
    pJ = pJ[S[i]]
    tail += (i,)
assert len(tail) == 63

# M[h] is the actual permutation on all roots for m(h) = u(h) w_0(J).
# D[h] is the set of images of theta under subwords of u(h) w_0(J).
# The tail's subwords fix theta; the full interval is right-W_J-saturated.
umin = np.empty((240, 240), dtype=np.int16)
D = np.zeros((240, 240), dtype=bool)
umin[0], D[0, 0] = identity, True
for h, (i, p) in enumerate(parent[1:], 1):
    umin[h] = S[i][umin[p]]
    D[h] = D[p] | D[p, S[i]]
M = umin[:, pJ]
L = (~pos[M[:, P]]).sum(axis=1)
assert np.array_equal(M[:, 0], identity)
assert np.array_equal(L, [len(v) + 63 for v in word])
assert not pos[M[:, B[J]]].any()

# Direct count over all 120 left reflections; independently count missing
# distinct quotient neighbors, which need not lift to edges between maxima.
deg = D[:, T].sum(axis=1)
q = deg - L[:, None]
c = 120 - L
adj = (G == 1) | (G == -2)
assert (adj.sum(axis=1) == 57).all()
missing = (~D).astype(int) @ adj.T.astype(int)
assert np.array_equal(q[D], (c[:, None] - missing)[D])
assert (q[D] >= 0).all() and (q.diagonal() == 0).all()

# Require t*m(mu) = m(t*mu) as group elements, not just at theta.
up = np.zeros_like(D)
perp = (G == 0) & pos[None, :]
for t in T:
    equal = (t[M] == M[t]).all(axis=1)
    assert np.array_equal(equal, ~(perp & ~pos[t][None, :]).any(axis=1))
    u = np.flatnonzero(equal & (L[t] > L))
    up[u, t[u]] = True
assert not (up & ~D.T).any()
cover = up & (L[None, :] == L[:, None] + 1)
closure = np.eye(240, dtype=bool)
for h in np.argsort(L):
    closure[h] |= closure[cover[:, h]].any(axis=0)
assert np.array_equal(closure, D)

divisor = S[6, ix[tuple(-v for v in theta)]]
s7 = S[6, 0]
assert (c[divisor], deg[divisor, 0], deg[divisor, s7], up[0, s7]) == (1, 119, 120, True)

hits, rows, rescue_counts = [], [], Counter()
for w in sorted(range(240), key=lambda h: (c[h] < 2, c[h], h)):
    positive = D[w] & (q[w] > 0)
    need = D[w] & (q[w] == 0) & D[positive].any(axis=0)
    nrescue = up[:, positive].sum(axis=1)
    bad = np.flatnonzero(need & (nrescue == 0))
    long_only = need & (nrescue > 0) & ~cover[:, positive].any(axis=1)
    for x in bad:
        zs = np.flatnonzero(positive & D[:, x])
        hits.append((w, x, zs[np.argmin(L[zs])]))
    rescue_counts.update(map(int, nrescue[need]))
    rows.append((int(c[w]), int(D[w].sum()), int(positive.sum()),
                 int(need.sum()), int(long_only.sum()), len(bad)))

rows = np.array(rows)
print("columns: tops, comparable (x,w), positive x, zero x with positive above,"
      " rescued only by noncovers, failures")
for label, mask in [(f"c={k}", rows[:, 0] == k) for k in (2, 3, 4, 5, 1, 0)] + [
        ("all", np.ones(240, dtype=bool))]:
    print(label, int(mask.sum()), *map(int, rows[mask, 1:].sum(axis=0)))
print("tops with zero x needing rescue:", int((rows[:, 3] > 0).sum()))
print("number of positive eligible lifts -> number of pairs:", sorted(rescue_counts.items()))

if hits:
    w, x, z = min(hits, key=lambda a: (int((up[a[1]] & D[a[0]]).sum()), int(c[a[0]])))
    def digits(v):
        return ''.join(str(i+1) for i in v)
    for name, h in [('x', x), ('z', z), ('w', w)]:
        print(name, "root", roots[h], "length", int(L[h]), "reduced word", digits(word[h]+tail))

    # Independent Bruhat test on full group elements: greedily strip right
    # descents while reading a reduced word for the bound from right to left.
    def le(batch, bound):
        g = batch.copy()
        for i in reversed(word[bound] + tail):
            take = ~pos[g[:, B[i]]]
            g[take] = g[take][:, S[i]]
        return (g == identity).all(axis=1)

    assert le(M[[x]], z)[0] and le(M[[z]], w)[0]
    def recount(h):
        return int(le(T[:, M[h]], w).sum())

    tx = T[:, M[x]]
    eligible = (le(tx, w) & (~pos[tx[:, B[J]]]).all(axis=1)
                & ((~pos[tx[:, P]]).sum(axis=1) > L[x]))
    ys = tx[eligible, 0]
    assert set(ys) == set(np.flatnonzero(up[x] & D[w]))
    dx, dz = recount(x), recount(z)
    assert dx == L[w] < dz and dz == deg[w, z]
    print("full-group recount: length(w), d(x), d(z) =", int(L[w]), dx, dz)
    print("all eligible neighbors: positive left normal, target root, length, degree")
    for a, y in zip(P[eligible], ys):
        dy = recount(y)
        assert dy == L[w]
        print(roots[a], roots[y], int(L[y]), dy)
```
