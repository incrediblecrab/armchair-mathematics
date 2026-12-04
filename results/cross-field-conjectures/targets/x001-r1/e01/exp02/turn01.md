```python
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction
import numpy as np

def search(p, q, R):
    G = np.array([(a, b) for a in range(-R, R + 1) for b in range(-R, R + 1)
                  if a*a + b*b == R*R], dtype=np.int64)
    def tuples(k):
        return np.array(list(combinations_with_replacement(range(len(G)), k)))
    X, Y = tuples(p), tuples(q)
    P, Q = list(combinations(range(p), 2)), list(combinations(range(q), 2))
    M = np.zeros((p + len(Q), q + len(P)), dtype=np.int64)
    M[:p, :q] = -1
    for k, (i, j) in enumerate(P):
        M[i, q+k], M[j, q+k] = 1, -1
    for k, (i, j) in enumerate(Q):
        M[p+k, i], M[p+k, j] = 1, -1
    signs = np.array(list(product((-1, 1), repeat=M.shape[1])))
    beta = int(np.abs(signs @ M.T).sum(axis=1).max())
    print("M shape, beta, R, grid size, core tuple pairs:",
          M.shape, beta, R, len(G), len(X)*len(Y), flush=True)

    delta = G[:, None, :] - G[None, :, :]
    SX, SY = G[X].sum(axis=1), G[Y].sum(axis=1)
    for d, e in [(2, 1), (3, 1), (4, 3)]:
        pick = ((delta * [d, e]) @ G.T).argmax(axis=2)
        def pair_terms(T, pairs):
            i, j = np.array(pairs).T
            a, b = T[:, i], T[:, j]
            aux = G[pick[a, b]]
            return delta[a, b].transpose(0, 2, 1) @ aux, aux
        A, bob_aux = pair_terms(X, P)
        B, alice_aux = pair_terms(Y, Q)
        B = B.transpose(0, 2, 1)
        best = [-1, -1]
        where = [None, None]
        for start in range(0, len(X), 16):
            sl = slice(start, start+16)
            # H = R^2 U^T M V, with independently projection-maximizing auxiliaries.
            H = (A[sl, None] + B[None]
                 - SX[sl, None, :, None] * SY[None, :, None, :])
            proj = d*H[:, :, 0, 0] + e*H[:, :, 1, 1]
            frob2 = (H*H).sum(axis=(2, 3))
            for k, scores in enumerate((proj, frob2)):
                a, b = np.unravel_index(scores.argmax(), scores.shape)
                val = int(scores[a, b])
                if val > best[k]:
                    best[k], where[k] = val, (start+a, b)

        def certificate(pos):
            a, b = pos
            U = np.vstack((G[X[a]], alice_aux[b]))
            V = np.vstack((G[Y[b]], bob_aux[a]))
            assert np.all((U*U).sum(axis=1) == R*R)
            assert np.all((V*V).sum(axis=1) == R*R)
            H = U.T @ M @ V
            return U, V, H, Fraction(int((H*H).sum()), R**4)

        U, V, H, f = certificate(where[0])
        assert int(d*H[0, 0] + e*H[1, 1]) == best[0]
        U2, V2, H2, f2 = certificate(where[1])
        assert f2 == Fraction(best[1], R**4)
        print("D", (d, e), "max projection", Fraction(best[0], R*R),
              "squared ratio to threshold",
              Fraction(best[0]**2, R**4 * beta**2 * (d*d + e*e)),
              "F^2 at projection maximum", f,
              "max F^2 across tested assignments", f2, flush=True)
        if f2 > beta**2:
            print("COUNTEREXAMPLE: M =", M.tolist(), "R =", R,
                  "R*U =", U2.tolist(), "R*V =", V2.tolist(),
                  "R^2*U^T*M*V =", H2.tolist(), "F^2 =", f2, "beta =", beta,
                  flush=True)

search(2, 3, 65)
search(3, 4, 5)
```
