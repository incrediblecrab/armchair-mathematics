```python
from collections import Counter
import sympy as s

lam, target = (3, 1), (1, 1, 1, 1)
n = sum(lam)
u, t = s.symbols("u t")

def partitions(total, cap):
    if total == 0:
        yield ()
    for k in range(min(total, cap), 0, -1):
        for rest in partitions(total - k, k):
            yield (k,) + rest

parts = list(partitions(n, n))
basis = [mu for mu in parts if all(sum(mu[:i]) <= sum(lam[:i])
                                    for i in range(1, n + 1))]
assert basis[0] == lam and target in basis

# Compute Schur functions in power sums using Newton's identity and Jacobi-Trudi.
p = s.symbols(f"p1:{n+1}")
h = [s.Integer(1)]
for r in range(1, n + 1):
    h.append(s.expand(sum(p[k-1] * h[r-k] for k in range(1, r+1)) / r))

def schur(mu):
    d = len(mu)
    mat = s.Matrix(d, d, lambda i, j: h[mu[i]-i+j] if mu[i]-i+j >= 0 else 0)
    return s.Poly(mat.det(method="berkowitz"), *p)

S = s.Matrix([[f.coeff_monomial(tuple(rho.count(k) for k in range(1, n+1)))
               for rho in parts] for f in map(schur, basis)])

# Section 2.5 gives <p_rho,p_rho>_u = z_rho / prod_i(1-u^rho_i).
# Scale the entire Gram matrix by D to do the linear solve over polynomials.
D = s.prod(1-u**k for k in range(1, n+1))
def scaled_norm(rho):
    z = s.prod(k**m * s.factorial(m) for k, m in Counter(rho).items())
    return s.cancel(D * z / s.prod(1-u**k for k in rho))

G = (S * s.diag(*map(scaled_norm, parts)) * S.T).applyfunc(s.expand)

# By triangularity the lower P's span the lower Schurs, so Theorem 2.1
# requires orthogonality to every lower Schur with leading coefficient 1.
A, b = G[1:, 1:], -G[1:, 0]
den = s.factor(A.det())
assert den != 0
coeff = [s.Integer(1)]
for j in range(A.cols):
    M = A.copy()
    M[:, j] = b
    coeff.append(s.cancel(M.det() / den))
assert (G[1:, :] * s.Matrix(coeff)).applyfunc(s.expand).is_zero_matrix

result = {mu: s.expand(c.subs(u, -t)) for mu, c in zip(basis, coeff)}
print("Source gaps:", [a-b for a, b in zip(lam, lam[1:])])
print("Schur expansion coefficients at -t:", result)
print("Target cubic coefficient:", result[target].coeff(t, 3))
```
