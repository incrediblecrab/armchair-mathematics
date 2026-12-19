```python
from itertools import combinations
from math import gcd
import sympy as s

x = s.symbols("x")
phi = {n: int(s.totient(n)) for n in range(2, 61)}
bases = [(a, b) for a, b in combinations(phi, 2)
         if phi[a] == phi[b] <= 12 and gcd(a, b) == 1 and b != 2*a]
C = {n: s.Poly(s.cyclotomic_poly(n, x), x, domain=s.ZZ)
     for pair in bases for n in pair}

print("eligible bases:", bases, flush=True)
unresolved = []
for a, b in bases:
    f, g = C[a], C[b]
    d = f.degree()
    H = f + g
    odd = next(i for i in range(d) if H.nth(i) % 2)
    assert H.content() == 1 and H.LC() == 2

    # P has no factor in X alone: f(Y),g(Y) are linearly independent
    # and f(X),g(X) have no common zero. At a full-degree fiber, every
    # bivariate factor therefore retains its positive Y-degree.
    possible = set(range(d + 1))
    certificate = []
    for t in (0, 1, -1, 2, -2, 3, -3, 4, 5, 7, 11, 13, 17):
        fiber = f.mul_ground(g.eval(t)) + g.mul_ground(f.eval(t))
        if fiber.degree() != d:
            continue
        unit, factors = fiber.factor_list()
        assert unit * s.prod(q**e for q, e in factors) == fiber
        degrees = [q.degree() for q, e in factors for _ in range(e)]
        sums = {0}
        for k in degrees:
            sums |= {i + k for i in sums}
        if possible - sums:
            possible &= sums
            certificate.append((t, degrees))
        if possible == {0, d}:
            break

    if possible == {0, d}:
        # The square obstruction in note 2 now certifies irreducibility
        # of P(X,XZ^2), without multivariate factorization.
        print((a, b), "irreducible P and pullback; (X, rational fiber degrees):",
              certificate, "odd coefficient (index,value):", (odd, H.nth(odd)),
              flush=True)
    else:
        unresolved.append((a, b))
        print((a, b), "unresolved; possible Y-degrees:", sorted(possible),
              "fibers:", certificate, flush=True)

print("bases requiring direct split investigation:", unresolved, flush=True)
```
