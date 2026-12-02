```python
from functools import cache
from itertools import product
from math import prod
import sympy as sp

q = sp.symbols("q")
Q = sp.Poly(q, q, domain=sp.ZZ)
one, zero = Q**0, Q*0

@cache
def gaussian(n, j):
    if not 0 <= j <= n:
        return zero
    if j == 0 or j == n:
        return one
    return gaussian(n-1, j-1) + Q**j * gaussian(n-1, j)

def experiment(k):
    top = (k, 6-k, 1)
    types = sorted((u for u in product(*(range(d+1) for d in top))
                    if u[2] == 1 or u[1:] == (0, 0)), key=lambda u: (sum(u), u))
    N = {}
    for v in types:
        for u in types:
            if all(a <= b for a, b in zip(u, v)):
                e = sum((v[i]-u[i])*u[j] for i in range(3) for j in range(i+1, 3))
                N[u, v] = Q**e * prod(gaussian(b, a) for a, b in zip(u, v))

    @cache
    def flags(v, mask):
        if not mask:
            return one
        r = mask.bit_length()
        rest = mask ^ (1 << (r-1))
        return sum((n * flags(u, rest) for (u, w), n in N.items()
                    if w == v and sum(u) == r), zero)

    beta = [flags(top, mask) for mask in range(64)]
    for bit in (1, 2, 4, 8, 16, 32):
        for mask in range(64):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    g = [zero]*4
    for s in range(32):  # stable subsets of ranks 1,...,5; complement in 1,...,6
        if not s & (s << 1):
            g[s.bit_count()] += beta[63 ^ s]
    d, c, b, a = g
    D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

    # Independent check at field order 2, directly by Definitions 2.4, 2.8, 3.1.
    # Matrix entry (u,v) sums over all children of type u in a fixed parent v.
    Z = sp.Matrix([[N.get((u,v), zero).eval(2) for v in types] for u in types])
    mu = Z.inv()
    rank = list(map(sum, types))
    n = len(types)
    g2 = [f.eval(2) for f in g]
    for x in (0, 2, 3, 4, 5, 6, 7):
        mu_rev = sp.Matrix(n, n, lambda i,j: mu[i,j]*x**(rank[j]-rank[i]) if i <= j else 0)
        chi_rev = mu_rev * Z
        h = [sp.Integer(1)]
        for j in range(1, n):
            h.append(sum(h[i]*(-1)**(rank[j]-rank[i])*chi_rev[i,j]
                         for i in range(j))/(x-1))
        assert h[-1] == sum(y*x**i*(1+x)**(6-2*i) for i,y in enumerate(g2))

    shifted = D.shift(2)  # D(2+y); positive coefficients certify the entire half-line.
    print("k", k, "gamma(q=2)", g2, "gamma q-degrees", [p.degree() for p in g], flush=True)
    print("D degree, LC, D(2):", D.degree(), D.LC(), D.eval(2),
          "min coeff of D(2+y):", min(shifted.all_coeffs()), flush=True)
    print("all real D-roots (isolators, multiplicities):",
          D.intervals(eps=sp.Rational(1, 10000)), flush=True)

for k in range(1, 6):
    experiment(k)
```
