```python
from itertools import permutations, product, combinations
import numpy as np

# Window p represents i -> p[i-1], with p(-i) = -p(i).
e = (1, 2, 3, 4, 5)
def mul(p, q):
    return tuple(p[a-1] if a > 0 else -p[-a-1] for a in q)

def length(p):
    return (sum(a < 0 for a in p)
            + sum((a > b) + (a + b < 0) for a, b in combinations(p, 2)))

W = sorted((tuple(a*s for a, s in zip(p, signs))
            for p in permutations(e) for signs in product((1, -1), repeat=5)),
           key=lambda p: (length(p), p))
idx = {p: i for i, p in enumerate(W)}
N = len(W)
L = np.array([length(p) for p in W], dtype=np.int16)
assert N == 3840 and W[0] == e and L[-1] == 25

# s0 negates position 1 on the right; si swaps positions i,i+1.
T, labels = [], []
for a in e:
    T.append(tuple(-v if v == a else v for v in e))
    labels.append(f"flip({a})")
for a, b in combinations(e, 2):
    for sign in (1, -1):
        T.append(tuple(sign*b if v == a else sign*a if v == b else v for v in e))
        labels.append(f"swap({a},{sign*b})")
S = [T[0]] + [T[labels.index(f"swap({i},{i+1})")] for i in range(1, 5)]
assert len(set(T)) == 25 and all(mul(t, t) == e for t in T)

R = np.array([[idx[mul(p, s)] for s in S] for p in W], dtype=np.intp)
A = np.array([[idx[mul(t, p)] for t in T] for p in W], dtype=np.intp)
desc = L[R] < L[:, None]
DR = (desc @ (1 << np.arange(5))).astype(np.uint8)
up = L[A] > L[:, None]
assert np.all(np.abs(L[R] - L[:, None]) == 1)
assert np.array_equal((L[A] < L[:, None]).sum(axis=1), L)

# Subword recursion: if w=v*s is reduced, I_w = I_v union I_v*s.
I = np.zeros((N, N), dtype=bool)
I[0, 0] = True
last = np.full(N, -1, dtype=int)
for w in range(1, N):
    j = last[w] = int(np.flatnonzero(desc[w])[0])
    v = R[w, j]
    I[w] = I[v] | I[v, R[:, j]]
assert I.diagonal().all() and I[-1].all()

pop = np.array([i.bit_count() for i in range(32)])
hist = np.zeros((6, 3), dtype=np.int64)
pairs = zero = regular = remote_only = 0
best = None
for w, row in enumerate(I):
    X = np.flatnonzero(row)
    neighbors = A[X]
    d = np.full(N, -1, dtype=np.int16)
    d[X] = row[neighbors].sum(axis=1)
    q = d[X] - L[w]
    assert q.min() == 0 and q.sum() == 2*L[X].sum() - int(L[w])*len(X)
    pairs += len(X)
    zero += int((q == 0).sum())
    pos = X[q > 0]
    if not len(pos):
        regular += 1
        continue

    D = DR[X] & DR[w]
    P = up[X] & (d[neighbors] > L[w])
    eligible = (DR[neighbors] & D[:, None]) == D[:, None]
    lookup = (q == 0) & P.any(axis=1)
    survives = (P & eligible).any(axis=1)
    partial = lookup & survives & (P & ~eligible).any(axis=1)
    miss = lookup & ~survives
    for col, mask in enumerate((lookup, partial, miss)):
        hist[:, col] += np.bincount(pop[D[mask]], minlength=6)

    # Directly check for a positive vertex anywhere above x, without Cor. 1.3.
    positive_above = I[pos].any(axis=0)[X]
    remote_only += int(((q == 0) & positive_above & ~lookup).sum())
    for k in np.flatnonzero(miss):
        x, J = int(X[k]), int(D[k])
        ys = neighbors[k, P[k]]
        # Prefer a hit for which no single generator hides all witnesses.
        collective = (int(np.bitwise_or.reduce(DR[ys])) & J) == J
        key = (not collective, int(L[w]), len(X), int(L[x]), w, x)
        if best is None or key < best[0]:
            best = (key, w, x, J)

print("tops, regular tops, comparable pairs, zero-defect pairs:",
      N, regular, pairs, zero)
print("zero-defect pairs with positive above but no positive upward neighbor:", remote_only)
print("|D| : pairs needing lookup, pairs hiding some but not all positives, hits")
for k, counts in enumerate(hist):
    print(k, *map(int, counts))

if best is not None:
    _, w, x, J = best
    row = I[w]
    def gens(mask):
        return [i for i in range(5) if int(mask) & (1 << i)]
    def cert(v):
        flags = row[A[v]]
        return (W[v], int(L[v]), gens(DR[v]), int(flags.sum()),
                hex(sum(1 << int(i) for i in np.flatnonzero(flags))))
    word, v = [], w
    while v:
        j = int(last[v])
        word.append(j)
        v = R[v, j]
    print("J, reduced word for w, |I_w|:", gens(J), word[::-1], int(row.sum()))
    print("incidence-mask bit labels, least significant first:", labels)
    print("certificate columns: window, length, right descents, degree, incidence mask")
    print("w:", cert(w))
    print("x:", cert(x))
    print("ALL upward neighbors in I_w: left reflection, eligible, certificate")
    for i, y in enumerate(A[x]):
        if up[x, i] and row[y]:
            print(labels[i], (int(DR[y]) & J) == J, cert(y))
```
