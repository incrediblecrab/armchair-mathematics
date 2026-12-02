```python
from functools import cache
from itertools import product
from math import comb, gcd
import sympy as sp

q = sp.symbols("q")
def P(n):
    return sp.Poly(n, q, domain=sp.ZZ)
Q, zero, one = P(q), P(0), P(1)

@cache
def gaussian(a, h):
    if h < 0 or h > a:
        return zero
    if h == 0:
        return one
    return gaussian(a-1, h-1) + Q**h * gaussian(a-1, h)

types = sorted(product(range(6), range(2), range(2)), key=sum)
top = (5, 1, 1)
def below(v):
    a, i, j = v
    return [(u, gaussian(a, h) * Q**((a-h)*(k+l)))
            for u in types for h, k, l in [u]
            if h <= a and k <= i and l <= j]
N = {v: below(v) for v in types}

@cache
def flag(v, mask):
    if not mask:
        return one
    r = mask.bit_length()
    rest = mask ^ (1 << (r-1))
    return sum((n * flag(u, rest) for u, n in N[v] if sum(u) == r), zero)

beta = [flag(top, m) for m in range(64)]
for bit in (1, 2, 4, 8, 16, 32):
    for m in range(64):
        if m & bit:
            beta[m] -= beta[m ^ bit]
g = [zero]*4
for s in range(32):
    if not (s & (s << 1)):
        g[s.bit_count()] += beta[63 ^ s]

# Independent incidence-kernel computation: first row of A^{-1}, then A^{-1}B.
F = {}
for v in types:
    r = sum(v)
    f = [zero]*(r+1)
    if r == 0:
        f[0] = one
    for u, n in N[v]:
        d = r - sum(u)
        if d:
            for t, c in enumerate(F[u]):
                w = (-1)**(d+1) * n * c
                for j in range(d+1):
                    f[t+j] += w
    F[v] = f
H = [zero]*8
for u, n in N[top]:
    d = 7 - sum(u)
    for t, c in enumerate(F[u]):
        H[t+d] += (-1)**d * n * c
Hg = [zero]*8
for j, c in enumerate(g):
    for i in range(7-2*j):
        Hg[i+j] += comb(6-2*j, i) * c
assert H == Hg
print("Symbolic A^{-1}B check passed.")
for i, p in enumerate(g):
    print("gamma", i, "=", sp.factor(p.as_expr()))

d, c, b, a = g
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
print("Discriminant: degree, leading coefficient =", D.degree(), D.LC())
content, factors = D.factor_list()
print("Content:", content)
for p, m in factors:
    print("factor multiplicity", m, "descending coefficients", p.all_coeffs())
print("All real discriminant roots (rational isolators, multiplicities):",
      D.intervals(eps=sp.Rational(1, 10000)))
for n in [2, 3]:
    cs = [int(p.eval(n)) for p in g]
    k = gcd(*cs)
    print("q =", n, "G coefficients ascending =", cs,
          "content =", k, "primitive discriminant =", D.eval(n)//k**4)
for shift in [0, 1, 2]:
    p = D.shift(shift)
    print("D(q+%d): number of negative coefficients, lowest nonzero power =" % shift,
          sum(int(v < 0) for v in map(int, p.all_coeffs())), min(t[0] for t,v in p.terms()))
```
