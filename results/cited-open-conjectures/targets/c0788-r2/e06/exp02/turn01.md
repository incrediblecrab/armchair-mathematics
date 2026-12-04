```python
from itertools import combinations
from collections import Counter
from math import comb
import numpy as np
from scipy.sparse import csr_matrix

n = 15
R = n * n

def strip(a, s):
    extra = set(sorted(range(n), key=lambda x: (a*x + s) % 17, reverse=True)[:4])
    return [(x, ((a*x + s)//17 + j) % n)
            for x in range(n) for j in range(2 + int(x in extra))]

def suffix_queries(P, length):
    # Coefficients of the inverse factors for the last one or two deletions.
    qs = list(combinations(range(len(P)), length))
    rows, cols, weights = [], [], []
    for row, q in enumerate(qs):
        x, y = P[q[0]]
        X, Y = P[q[1]] if length == 2 else (0, 0)
        for u in range(n + 1):
            for v in range(n + 1 - u if length == 2 else 1):
                h = u + v
                r = ((-u*x - v*X) % n)*n + ((-u*y - v*Y) % n)
                rows.append(row)
                cols.append((n-h)*R + r)
                weights.append((-1)**h)
    W = csr_matrix((np.array(weights, dtype=np.int64), (rows, cols)),
                   shape=(len(qs), (n+1)*R))
    return qs, W

def independent_count(A):
    def half(B):
        states = [(0, 0, 0)]
        for x, y in B:
            states += [(k+1, (u+x) % n, (v+y) % n) for k, u, v in states]
        return Counter(states)
    L, H = half(A[:len(A)//2]), half(A[len(A)//2:])
    return sum(c * H[n-k, (-u) % n, (-v) % n] for (k, u, v), c in L.items())

def test(a, s):
    P = strip(a, s)
    m = len(P)
    assert m == len(set(P)) == 34  # 11 double columns and 4 triple columns.
    F = np.zeros((n+1, n, n), dtype=np.int64)
    F[0, 0, 0] = 1
    for x, y in P:
        F[1:] += np.roll(F[:-1], (x, y), axis=(1, 2))
    F = F.reshape(n+1, R)
    assert F.sum(axis=1).tolist() == [comb(m, k) for k in range(n+1)]
    X, Y = np.indices((n, n))
    back = [(((X-x) % n)*n + (Y-y) % n).ravel() for x, y in P]

    def remove(T, i):
        U = np.empty_like(T)
        U[..., 0, :] = T[..., 0, :]
        for h in range(1, n+1):
            U[..., h, :] = T[..., h, :] - np.take(U[..., h-1, :], back[i], axis=-1)
        return U

    one = [remove(F, i) for i in range(m)]
    two = {(i, j): remove(one[i], j) for i, j in combinations(range(m), 2)}
    # Four deletions implement the literal request; five test the 29-point hypothesis.
    queries = {d: suffix_queries(P, d-3) for d in (4, 5)}
    best = {d: 10**18 for d in queries}
    seen, totals, ties, zeros, witness = Counter(), Counter(), Counter(), Counter(), {}

    for k in range(2, m-1):
        pref = list(combinations(range(k), 2))
        T = remove(np.stack([two[q] for q in pref]), k)
        B = np.ascontiguousarray(T.reshape(len(pref), -1).T)
        for d, (qs, W) in queries.items():
            ids = [i for i, q in enumerate(qs) if q[0] > k]
            if not ids:
                continue
            V = W[ids] @ B
            low = int(V.min())
            assert low >= 0
            seen[d] += V.size
            totals[d] += int(V.sum())
            zeros[d] += int(np.count_nonzero(V == 0))
            if low < best[d]:
                row, col = np.unravel_index(V.argmin(), V.shape)
                witness[d] = pref[col] + (k,) + qs[ids[row]]
                best[d], ties[d] = low, 0
            if low == best[d]:
                ties[d] += int(np.count_nonzero(V == low))

    for d in queries:
        assert seen[d] == comb(m, d)
        # Each original zero sum survives exactly this many deletion patterns.
        assert totals[d] == int(F[n, 0]) * comb(m-n, d)
        D = witness[d]
        A = [p for i, p in enumerate(P) if i not in D]
        recount = independent_count(A)
        assert recount == best[d]
        print(f"(a,s)=({a},{s}) size={len(A)} tested={seen[d]} zero_free={zeros[d]} "
              f"min={best[d]} ties={ties[d]} deleted={[P[i] for i in D]} "
              f"independent_recount={recount}", flush=True)

for a in (3, 5, 7):
    for s in (0, 8):
        test(a, s)
```
