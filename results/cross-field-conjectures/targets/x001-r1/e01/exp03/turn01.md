```python
from itertools import product, combinations_with_replacement
from math import gcd, lcm, isqrt
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.linalg import qr

S = np.array([(1,) + s for s in product((-1, 1), repeat=5)], dtype=int)
patterns = set()
for p in combinations_with_replacement(range(4), 6):
    if gcd(*p) != 1:
        continue
    orth = S[S @ p == 0]
    if len(orth) >= 5 and sp.Matrix(orth.tolist()).rank() == 5:
        patterns.add(p)

H = np.array([h for h in product(range(-3, 4), repeat=6)
              if next((x for x in h if x), 0) > 0
              and tuple(sorted(map(abs, h))) in patterns], dtype=int)
A = np.abs(H @ S.T)
U5 = np.array([[5,0,0], [0,5,0], [0,0,5], [3,4,0], [0,3,4], [4,0,3]])
print("ray patterns:", sorted(patterns), "rays modulo sign:", len(H), flush=True)

def upper_vertex(b):
    # Minimize sum(z) with A z >= b. Reconstruct the proposed vertex exactly.
    sol = linprog(np.ones(len(S)), A_ub=-A, b_ub=-b, method="highs-ds")
    assert sol.success, sol.message
    J = np.flatnonzero(sol.x > 1e-8)
    I = np.flatnonzero(np.abs(A @ sol.x - b) < 1e-6)
    _, _, piv = qr(A[np.ix_(I, J)].T.astype(float), pivoting=True, mode="economic")
    I = I[piv[:len(J)]]
    x = sp.Matrix(A[np.ix_(I, J)].tolist()).inv() * sp.Matrix(b[I].tolist())
    den = lcm(*(int(t.q) for t in x))
    z = [0] * len(S)
    for j, t in zip(J, x):
        z[j] = int(t * den)
    assert min(z) >= 0
    Az = [int(v) for v in A.astype(object) @ z]
    assert all(v >= den * int(t) for v, t in zip(Az, b))
    return z, Az

for diag, d in [((6,3,2), 7), ((12,4,3), 13)]:
    N = [int(t) for t in np.sum(((H @ U5) * diag)**2, axis=1)]
    B = 25 * (diag[0]**2 + diag[1]**2)
    # CHSH primal: weight 1/2 on each of e1+e2, e1-e2.
    # Its exact objective squared is B/(5d)^2; normalize the LP by its objective.
    chsh2 = F(B, (5*d)**2)
    best = None
    for D in (1, 2, 4, 8, 16, 32, 64, 256, 1024, 10**6):
        lo = [isqrt(n * D**2 // B) for n in N]
        hi = np.array([k + int(B*k*k < n*D**2) for n, k in zip(N, lo)])
        z, Az = upper_vertex(hi)
        total = sum(z)
        # With probabilities z_s/total, compute the least squared upper bound
        # on the ORIGINAL objective by exact cross-multiplication on all rays.
        bound2 = max(F(n*total**2, (5*d*v)**2) for n, v in zip(N, Az) if n)
        assert bound2 >= chsh2
        if best is None or bound2 < best[0]:
            g = gcd(*z)
            best = (bound2, [v//g for v in z], D)
        if bound2 == chsh2:
            break

    bound2, counts, grid = best
    Az = [int(v) for v in A.astype(object) @ counts]
    total = sum(counts)
    gaps = [bound2.numerator*(5*d*v)**2 - bound2.denominator*n*total**2
            for n, v in zip(N, Az)]
    assert min(gaps) >= 0
    print("W:", diag, "/", d, "CHSH lower squared:", chsh2,
          "certified upper squared:", bound2, "rounding grid:", grid)
    print("sign counts in (1, lexicographic tail -1 before +1) order:",
          counts, "total:", total)
    print("minimum integer slack:", min(gaps), "tight rays:",
          [h.tolist() for h, g in zip(H, gaps) if not g][:12], flush=True)

    if bound2 != chsh2:
        D = 10**7
        lo = np.array([isqrt(n * D**2) // (5*d) for n in N])
        sol = linprog(-lo.astype(float)/D, A_ub=A.T,
                      b_ub=np.ones(len(S)), method="highs-ds")
        assert sol.success, sol.message
        J = np.flatnonzero(sol.x > 1e-10)
        weights = [max(0, round(float(sol.x[j])*10**9)) for j in J]
        beta = max(int(v) for v in A[J].T.astype(object) @ weights)
        lower = F(sum(w*int(lo[j]) for w, j in zip(weights, J)), D*beta)
        print("certified lower:", lower, "unnormalized beta_C:", beta,
              "columns (weight,h):", [(w, H[j].tolist()) for w,j in zip(weights,J)])
        if lower > 1:
            Q = sp.zeros(3)
            for w,j in zip(weights,J):
                if not w or not N[j]:
                    continue
                a = sp.Matrix((H[j] @ U5).tolist())
                b = sp.diag(*diag)*a
                Q += w*a*b.T/(5*sp.sqrt(N[j]))
            print("Frobenius squared for unnormalized columns:",
                  sp.expand(sum(t*t for t in Q)), "classical squared:", beta**2)
```
