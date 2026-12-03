```python
from collections import Counter
import numpy as np

I = np.eye(8, dtype=np.int64)
C = 2 * I
for i, j in [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 7)]:
    C[i, j] = C[j, i] = -1
theta = np.array([2, 4, 6, 5, 4, 3, 2, 3], dtype=np.int64)
assert np.array_equal(C @ theta, I[6])
J = [0, 1, 2, 3, 4, 5, 7]
S = np.array([I - np.outer(I[i], C[i]) for i in range(8)])

R, U, words = [theta], [I], [()]
idx = {tuple(theta): 0}
trans = []
for a, eta in enumerate(R):
    row = []
    for i, s in enumerate(S):
        z = s @ eta
        key = tuple(z)
        if key not in idx:
            idx[key] = len(R)
            R.append(z)
            U.append(s @ U[a])
            words.append((i,) + words[a])
        row.append(idx[key])
    trans.append(row)
R, U, trans = np.array(R), np.array(U), np.array(trans)
n = len(R)
L = np.array(list(map(len, words)))
P = R[np.all(R >= 0, axis=1)]
assert (n, len(P), int(L.max())) == (240, 120, 57)
assert np.array_equal(U @ theta, R)
assert np.all(U[:, :, J] >= 0)
assert np.array_equal(((U @ P.T).sum(axis=1) < 0).sum(axis=1), L)

le = np.zeros((n, n), dtype=bool)
le[0, 0] = True
for b in range(1, n):
    i = words[b][0]
    parent = trans[b, i]
    lower = np.flatnonzero(le[:, parent])
    le[lower, b] = le[trans[lower, i], b] = True

T = np.array([I - np.outer(p, p @ C) for p in P])
images = np.array([[idx[tuple(z)] for z in R @ t.T] for t in T])
quot = np.zeros((n, n), dtype=bool)
lift = np.zeros_like(quot)
for a in range(n):
    dest = images[:, a]
    moving = dest != a
    assert moving.sum() == 57 and len(set(dest[moving])) == 57
    quot[a, dest[moving]] = True
    products = T @ U[a]
    same = np.all(products == U[dest], axis=(1, 2))
    minimal = np.all(products[:, :, J] >= 0, axis=(1, 2))
    assert np.array_equal(same, minimal)
    lift[a, dest[moving & same]] = True
assert np.array_equal(quot, quot.T) and np.array_equal(lift, lift.T)
assert np.array_equal(quot, ((R @ C @ R.T) == 1) | np.all(R[:, None] == -R[None, :], axis=2))
up = L[:, None] < L[None, :]
assert np.all(le[quot & up])
cover = lift & (L[:, None] + 1 == L[None, :])
reach = np.eye(n, dtype=bool)
for b in range(n):
    parents = np.flatnonzero(cover[:, b])
    if len(parents):
        reach[:, b] |= reach[:, parents].any(axis=1)
assert np.array_equal(reach, le)

degree = np.stack([le[images[:, a]].sum(axis=0) for a in range(n)])
# Outside the ideal, none of the 63 fixing reflections lands in the ideal.
assert np.array_equal(degree, 63 * le + quot.astype(np.int64) @ le.astype(np.int64))
q = degree - (63 + L[None, :])
assert np.all(q[le] >= 0)
s7 = trans[0, 6]
cal = idx[tuple(-R[s7])]
calibration = (int(63 + L[cal]), int(degree[0, cal]), int(degree[s7, cal]), bool(lift[0, s7]))
assert calibration == (119, 119, 120, True)
print("calibration (length(w), d(h), d(s7 h), edge):", calibration)

positive = le & (q > 0)
critical = le & (q == 0) & ((le.astype(np.int64) @ positive.astype(np.int64)) > 0)
raw = (quot & up).astype(np.int64) @ positive.astype(np.int64)
kept = (lift & up).astype(np.int64) @ positive.astype(np.int64)
pairs = [(int(a), int(b)) for a, b in zip(*np.nonzero(critical))]
bad = [(a, b) for a, b in pairs if kept[a, b] == 0]
drops = [(a, b) for a, b in pairs if kept[a, b] < raw[a, b]]
print("tops, comparable pairs, zero bottoms, zero with positive above:",
      n, int(le.sum()), int((le & (q == 0)).sum()), len(pairs))
print("critical tops, any loss, raw zero, kept zero:",
      len({b for a, b in pairs}), len(drops), int((raw[critical] == 0).sum()), len(bad))
print("critical positive-edge totals (before, after):", int(raw[critical].sum()), int(kept[critical].sum()))
print("before/after histogram:", sorted(Counter((int(raw[p]), int(kept[p])) for p in pairs).items()))

def root(a):
    return tuple(map(int, R[a]))

if pairs:
    a, b = min(bad or drops or pairs, key=lambda p:
               (int(kept[p]), int(L[p[1]]), int(L[p[0]]), p))
    surv = np.flatnonzero(lift[a] & up[a] & le[:, b])
    lost = np.flatnonzero(quot[a] & up[a] & ~lift[a] & positive[:, b])
    witnesses = np.flatnonzero(le[a] & positive[:, b])
    c = int(lost[0] if len(lost) else witnesses[0])
    assert c in witnesses

    # Independent check on the selected interval, in W itself:
    # construct h and strip right descents along a full reduced word for w.
    H, hword = I.copy(), []
    while True:
        i = next((i for i in J if np.all(H[:, i] >= 0)), None)
        if i is None:
            break
        H = H @ S[i]
        hword.append(i)
    assert len(hword) == 63
    X = U @ H
    fullword = words[b] + tuple(hword)
    assert int(((X[b] @ P.T).sum(axis=0) < 0).sum()) == len(fullword)

    def below(matrices, word):
        A = matrices.copy()
        for i in reversed(word):
            neg = np.all(A[:, :, i] <= 0, axis=1)
            A[neg] = A[neg] @ S[i]
        return np.all(A == I, axis=(1, 2))

    assert np.array_equal(below(X, fullword), le[:, b])
    assert below(X[[a]], words[c] + tuple(hword))[0]
    reflect_x = {m.tobytes() for m in T @ X[a]}
    direct_surv = [z for z in range(n) if L[a] < L[z] and le[z, b] and X[z].tobytes() in reflect_x]
    assert direct_surv == surv.tolist()
    for z in set(surv.tolist() + lost.tolist() + [a, b, c]):
        assert int(below(T @ X[z], fullword).sum()) == int(degree[z, b])

    print("COUNTEREXAMPLE" if bad else "NON-COUNTEREXAMPLE")
    for name, v in [('eta', a), ('nu', b), ('witness', c)]:
        print(name, root(v), "u-word", tuple(i + 1 for i in words[v]),
              "max-lift length", int(63 + L[v]), "ambient degree", int(degree[v, b]))
    print("positive edges before/after:", int(raw[a, b]), int(kept[a, b]))
    print("all surviving upward neighbors (root, ambient degree):",
          [(root(z), int(degree[z, b])) for z in surv])
    print("excluded positive reflected roots (root, ambient degree):",
          [(root(z), int(degree[z, b])) for z in lost])
```
