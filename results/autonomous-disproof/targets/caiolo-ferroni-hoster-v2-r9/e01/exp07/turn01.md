```python
from collections import Counter
from functools import cache
from math import comb
import sympy as sp

@cache
def partitions(n):
    if n == 0:
        return ((),)
    out = []
    for p in partitions(n - 1):
        out.append(p + ((n - 1,),))
        for i, g in enumerate(p):
            out.append(p[:i] + (g + (n - 1,),) + p[i+1:])
    return tuple(out)

# b free blocks; u=-1 means a nonempty zero block. Otherwise the zero
# block is empty and free blocks 1,...,u are unmarked coordinate singletons.
@cache
def transitions(b, u):
    counts = Counter()
    for p in partitions(b + 1):
        nb = len(p) - 1
        if nb == b:
            continue
        absorbed = len(p[0]) - 1
        if u >= 0 and absorbed == 1 and p[0][1] <= u:
            continue
        nu = -1 if u < 0 or absorbed else sum(
            len(g) == 1 and g[0] <= u for g in p[1:])
        counts[nb, nu, b - absorbed - nb] += 1
    return counts

def compute(m):
    # Z(v)_ij = v^(rank difference) Z_ij. The twisted reverse kernel is
    # Z(-x)^(-1) Z(-1), hence A H* = Z(-x), where
    # A_ij = (-1)^d (1+x+...+x^d) Z_ij and A_ii = 1.
    @cache
    def top_column(b, u):
        if b == 0:
            return (1,)
        h = [0] * (b + 1)
        h[b] = (-1)**b
        for (nb, nu, e), count in transitions(b, u).items():
            d = b - nb
            weight = (-1)**d * count * m**e
            for i, c in enumerate(top_column(nb, nu)):
                for j in range(d + 1):
                    h[i+j] -= weight * c
        assert h.pop() == 0 and h == h[::-1]
        return tuple(h)

    h = top_column(7, 4)
    gamma = []
    for j in range(4):
        gamma.append(h[j] - sum(c * comb(6-2*k, j-k)
                                for k, c in enumerate(gamma)))
    assert sum(count * m**e for (nb, nu, e), count in transitions(7, 4).items()
               if nb == 6) == 3 + 21*m
    return h, gamma

m, t = sp.symbols("m t")
samples = {}
for k in range(3, 10):
    h, samples[k] = compute(k)
    print("m =", k, "gamma =", samples[k])
    if k == 3:
        print("H*, ascending =", h)

# On a bottom-to-top flag the exponent is 7 minus the total number of
# old free blocks absorbed into zero, so it is at most 6.
g = [sp.Poly(sp.interpolate([(k, row[j]) for k, row in samples.items()], m), m)
     for j in range(4)]
print("gamma coefficient polynomials, ascending order of t:")
for p in g:
    print(sp.factor(p.as_expr()))

a, b, c, d = reversed(g)
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
print("discriminant degree, value at 3, leading coefficient:",
      D.degree(), D.eval(3), D.LC())
print("all real discriminant isolators (interval, multiplicity):",
      D.intervals(eps=sp.Rational(1, 1000)))
shift = sp.Poly(m + 3, m)
print("minimum coefficient of D(m+3):", min(D.compose(shift).all_coeffs()))
print("minimum coefficients of gamma_j(m+3):",
      [min(p.compose(shift).all_coeffs()) for p in g])

# Look for two simple rational separators valid on the entire parameter ray.
shifted = [p.compose(shift) for p in g]
points = sorted({sp.Rational(-i, j) for i in range(1, 31) for j in range(1, 21)},
                key=lambda q: (abs(q.p) + q.q, q))
def uniform_sign(q):
    p = sum((v*q**j for j, v in enumerate(shifted)), sp.Poly(0, m))
    cs = p.all_coeffs()
    return 1 if min(cs) > 0 else -1 if max(cs) < 0 else 0
signs = {q: uniform_sign(q) for q in points}
pair = next(((p, q) for p in points if signs[p] == 1
             for q in points if p < q and signs[q] == -1), None)
if pair:
    print("uniform separators (+ then -):", pair)
    for q in pair:
        print("gamma at", q, "after m -> m+3, factored:",
              sp.factor(sum(v.as_expr()*q**j for j, v in enumerate(shifted))))
```
