```python
from functools import cache
from math import comb
import sympy as sp

@cache
def gaussian(q, i, a):
    if not 0 <= a <= i:
        return 0
    if a == 0 or a == i:
        return 1
    return gaussian(q, i-1, a-1) + q**a * gaussian(q, i-1, a)

@cache
def flags(q, i, j, mask):
    if not mask:
        return 1
    r = mask.bit_length()
    rest = mask ^ (1 << (r-1))
    return sum(gaussian(q, i, a) * comb(j, r-a) * flags(q, a, r-a, rest)
               for a in range(max(0, r-j), min(i, r)+1))

def gamma(q, n):
    h = [flags(q, 4, n, m) for m in range(32)]
    for bit in (1, 2, 4, 8, 16):
        for m in range(32):
            if m & bit:
                h[m] -= h[m ^ bit]
    return tuple(sum(h[31 ^ s] for s in range(16)
                     if not (s & (s >> 1)) and s.bit_count() == k)
                 for k in range(3))

# A projective flag refines to a full flag in dimension 4, so its
# Gaussian product has q-degree at most 6. The top Boolean choice
# contributes binom(n,j) with j <= 5; lower choices are independent of n.
u, v = sp.symbols("u v")  # q-2, n-6
def poly(expr):
    return sp.Poly(expr, u, v, domain=sp.QQ)

def newton_basis(z, d):
    basis = [poly(1)]
    for k in range(d):
        basis.append((basis[-1] * poly(z-k)).mul_ground(sp.Rational(1, k+1)))
    return basis

def differences(row):
    out = []
    while row:
        out.append(row[0])
        row = [b-a for a, b in zip(row, row[1:])]
    return out

U, V = newton_basis(u, 6), newton_basis(v, 5)
grid = [[gamma(2+i, 6+j) for j in range(6)] for i in range(7)]
def reconstruct(k):
    rows = [differences([g[k] for g in row]) for row in grid]
    return sum((c * U[i] * V[j] for j in range(6)
                for i, c in enumerate(differences([row[j] for row in rows]))),
               poly(0))

A, B, C = (reconstruct(k) for k in range(3))
D = B*B - 4*A*C
for q, n in [(2, 6), (3, 12), (11, 6), (17, 17**2), (64, 64**3)]:
    g = gamma(q, n)
    assert g == tuple(p.eval({u:q-2, v:n-6}) for p in (A, B, C))
    print("q,n =", q, n, "gamma =", g, "discriminant =", g[1]**2-4*g[0]*g[2])

for name, p in zip(("A", "B", "C", "D"), (A, B, C, D)):
    neg = [(m, c) for m, c in p.terms() if c < 0]
    print(name, "shifted bidegree", p.degree_list(), "nonzero coefficients",
          len(p.terms()), "constant", p.coeff_monomial((0, 0)),
          "negative coefficients", len(neg), "first negatives", neg[:4])

# A fixed negative test point can yield a smaller certificate than D:
# positive constant and nonnegative coefficients of -b² gamma(-a/b).
for a, b in [(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
             (1, 8), (1, 10), (2, 3), (2, 5), (2, 7), (3, 8)]:
    sep = a*b*B - b*b*A - a*a*C
    if sep.coeff_monomial((0, 0)) > 0 and min(sep.coeffs()) >= 0:
        print("uniform separator t =", -sp.Rational(a, b),
              "constant =", sep.coeff_monomial((0, 0)))
        print("120 times separator, rows [u^i], columns [v^0,...,v^5]:")
        for i in range(7):
            print([120*sep.coeff_monomial((i, j)) for j in range(6)])
        break
```
