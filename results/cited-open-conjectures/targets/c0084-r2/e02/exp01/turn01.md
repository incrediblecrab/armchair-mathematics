```python
import numpy as np
from collections import Counter

I = np.eye(8, dtype=np.int64)
A = 2 * I
for i, j in [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (3, 8)]:
    A[i-1, j-1] = A[j-1, i-1] = -1
S = np.array([I - np.outer(I[i], A[i]) for i in range(8)])
theta = np.array([2, 4, 6, 5, 4, 3, 2, 3])
assert np.array_equal(A @ theta, I[6])
key = lambda v: tuple(v.tolist())

# BFS stores p_rho as a matrix and a word in product order.
roots, P, words = [theta], [I], [""]
index, parent, step = {key(theta): 0}, [-1], [-1]
k = 0
while k < len(roots):
    for i, v in enumerate(S @ roots[k]):
        if key(v) not in index:
            index[key(v)] = len(roots)
            roots.append(v)
            P.append(S[i] @ P[k])
            words.append(str(i+1) + words[k])
            parent.append(k)
            step.append(i)
    k += 1
R, P = np.array(roots), np.array(P)
N = len(R)
positive = R[(R >= 0).all(axis=1)]
assert (N, len(positive)) == (240, 120)
T = np.array([I - np.outer(b, b @ A) for b in positive])
J = [i for i in range(8) if i != 6]

H, hword = I.copy(), ""
while True:
    j = next((j for j in J if (H[:, j] >= 0).all()), None)
    if j is None:
        break
    H = H @ S[j]
    hword += str(j+1)
assert len(hword) == 63 and np.array_equal(H @ theta, theta)
M = P @ H
L = np.array([63 + len(s) for s in words])
assert (M[:, :, J] <= 0).all()
assert np.array_equal(((M @ positive.T) <= 0).all(axis=1).sum(axis=1), L)
assert np.array_equal(M[index[key(-theta)]], -I)

# le[x,w] from projected subwords: prepending s adds the simple image
# of the preceding ideal. The base ideal [e,H] projects to theta alone.
simple = np.array([[index[key(v)] for v in R @ s.T] for s in S])
le = np.zeros((N, N), dtype=bool)
le[0, 0] = True
for w in range(1, N):
    old = le[:, parent[w]]
    le[:, w] = old | old[simple[step[w]]]

# Reflection degree counts coset hits, but eligibility requires matrix equality.
end = np.array([[index[key(v)] for v in R @ t.T] for t in T])
degree = le[end, :].sum(axis=0)
inner = R @ A @ R.T
assert np.array_equal(degree, 63*le + ((inner == 1) | (inner == -2)).astype(int) @ le)
edge = np.zeros_like(le)
for t, y in zip(T, end):
    exact = ((t @ M) == M[y]).all(axis=(1, 2))
    x = np.flatnonzero(exact & (L < L[y]))
    edge[x, y[x]] = True

# Independent order check: close the genuine maximal-lift covers transitively.
cover = edge & (L[None, :] == L[:, None] + 1)
closure = np.eye(N, dtype=bool)
for w in range(N):
    closure[:, w] |= closure[:, cover[:, w]].any(axis=1)
assert np.array_equal(closure, le)

atom = simple[6, 0]
cal = index[key(S[6] @ (-theta))]
assert np.array_equal(M[cal], S[6] @ (-I)) and edge[0, atom]
print("calibration (length, base degree, atom degree, ideal size):",
      (int(L[cal]), int(degree[0, cal]), int(degree[atom, cal]), int(le[:, cal].sum())))

q = degree - L[None, :]
assert (q[le] >= 0).all() and (q.diagonal() == 0).all()
pos = le & (q > 0)
zero = le & (q == 0)
rise = zero & ((le.astype(int) @ pos) > 0)
n = edge.astype(int) @ pos
nc = cover.astype(int) @ pos
eligible = edge.astype(int) @ le
hist = lambda a: dict(sorted(Counter(map(int, a)).items()))
print("tops, comparable pairs, positive starts, zero starts, zero starts with rise:",
      N, int(le.sum()), int(pos.sum()), int(zero.sum()), int(rise.sum()))
print("tops with a zero-start rise:", int(rise.any(axis=0).sum()))
print("defective eligible neighbors per rise:", hist(n[rise]))
print("defective eligible covers per rise:", hist(nc[rise]))
print("counterexamples:", int((rise & (n == 0)).sum()))

if rise.any():
    pairs = [tuple(map(int, a)) for a in np.argwhere(rise)]
    x, w = min(pairs, key=lambda a: (n[a], nc[a], eligible[a], L[a[1]], a))
    z = int(np.flatnonzero(le[x] & pos[:, w])[0])
    def describe(i):
        return (key(R[i]), words[i] or "e", int(L[i]), int(degree[i, w]))
    print("sample minimizing defective neighbors; entries = (root, p-word, maximal length, degree)")
    print("x:", describe(x), "z:", describe(z), "w:", describe(w))
    print("all eligible neighbors:", [describe(int(y)) for y in np.flatnonzero(edge[x] & le[:, w])])
    print("w0(J) word, appended on the right:", hword)
```
