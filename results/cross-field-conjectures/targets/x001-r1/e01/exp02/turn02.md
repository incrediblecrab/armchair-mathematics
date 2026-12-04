```python
from itertools import combinations, combinations_with_replacement, product
from math import isqrt
import numpy as np
import sympy as sp

def search(p, q, R):
    G = np.array([(a, b) for a in range(-R, R+1) for b in range(-R, R+1)
                  if a*a + b*b == R*R], dtype=np.int64)
    def tuples(k):
        return np.array(list(combinations_with_replacement(range(len(G)), k)))
    X, Y = tuples(p), tuples(q)
    SX, SY = G[X].sum(axis=1), G[Y].sum(axis=1)
    P, Q = list(combinations(range(p), 2)), list(combinations(range(q), 2))
    M = np.zeros((p+len(Q), q+len(P)), dtype=np.int64)
    M[:p, :q] = -1
    for k, (i, j) in enumerate(P):
        M[i, q+k], M[j, q+k] = 1, -1
    for k, (i, j) in enumerate(Q):
        M[p+k, i], M[p+k, j] = 1, -1
    signs = np.array(list(product((-1, 1), repeat=M.shape[1])))
    beta = int(np.abs(signs @ M.T).sum(axis=1).max())
    K = 10**9
    for d, e in [(2, 1), (3, 1), (4, 3)]:
        w = (G[:, None, :] - G[None, :, :]) * [d, e]
        N = (w*w).sum(axis=2)
        # Work in units of 1/(K R^2). An unrestricted unit auxiliary
        # contributes exactly K R sqrt(N[i,j]) in these units.
        def root_bounds(n):
            z = (K*R)**2 * int(n)
            a = isqrt(z)
            return a, a + int(a*a != z)
        bounds = np.array([[root_bounds(n) for n in row] for row in N],
                          dtype=np.int64)
        def pair_bounds(T, pairs):
            i, j = np.array(pairs).T
            return bounds[T[:, i], T[:, j]].sum(axis=1)
        A, B = pair_bounds(X, P), pair_bounds(Y, Q)
        def blocks():
            for i in range(0, len(X), 32):
                sl = slice(i, i+32)
                c = -((SX[sl] * [d, e]) @ SY.T) * K
                yield i, c+A[sl, None, 0]+B[None, :, 0], c+A[sl, None, 1]+B[None, :, 1]
        lower = max(int(lo.max()) for _, lo, _ in blocks())
        candidates = {}
        upper = lower
        for offset, _, hi in blocks():
            upper = max(upper, int(hi.max()))
            for i, j in zip(*np.where(hi >= lower)):
                a, b = X[offset+i], Y[j]
                cross = -int((SX[offset+i]*[d, e]) @ SY[j])
                ns = tuple(sorted([int(N[a[k], a[l]]) for k,l in P]
                                  + [int(N[b[k], b[l]]) for k,l in Q]))
                candidates.setdefault((cross, ns), (a, b))

        def exact_score(key):
            c, ns = key
            return (c + R*sum(sp.sqrt(n) for n in ns)) / R**2
        key = max(candidates, key=exact_score)
        best = exact_score(key)
        a, b = candidates[key]
        def aux(T, pairs):
            rows = []
            for i, j in pairs:
                z = sp.Matrix(w[T[i], T[j]].tolist())
                rows.append((z/z.norm() if z.norm() else sp.Matrix([1, 0])).T)
            return sp.Matrix.vstack(*rows)
        U = (sp.Matrix(G[a].tolist())/R).col_join(aux(b, Q))
        V = (sp.Matrix(G[b].tolist())/R).col_join(aux(a, P))
        H = U.T * sp.Matrix(M.tolist()) * V
        assert sp.simplify(d*H[0,0] + e*H[1,1] - best) == 0
        f2 = sp.expand(sum(h*h for h in H))
        threshold2 = beta**2 * (d*d + e*e)
        print("shape", M.shape, "R", R, "D", (d,e), "beta", beta,
              "exact max projection (unrestricted auxiliaries)", best,
              "upper certificate", f"{upper}/{K*R**2}",
              "upper^2 < threshold^2:", upper**2 < (K*R**2)**2 * threshold2,
              "F^2 at maximizer", f2, flush=True)
        if f2 > beta**2:
            print("COUNTEREXAMPLE: M =", M.tolist(), "U =", U.tolist(),
                  "V =", V.tolist(), "U^T M V =", H.tolist(), flush=True)

search(2, 3, 65)
search(3, 4, 5)
```
