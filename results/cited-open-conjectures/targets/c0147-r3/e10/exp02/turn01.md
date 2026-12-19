```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import factorial, prod
import numpy as np
import sympy as sp

mu, lam, k = (5, 4, 2), (3, 2, 2, 2, 1, 1), 3
n = sum(mu)
q = sp.symbols("q")
one = sp.Poly(1, q, domain=sp.ZZ)

def partitions(s, cap):
    if s == 0:
        yield ()
    for a in range(min(s, cap), 0, -1):
        for tail in partitions(s-a, a):
            yield (a,) + tail

def prefixes(a):
    return tuple(accumulate(a + (0,) * (n-len(a))))

@cache
def chi(a, rho):
    if not rho:
        return int(not a)
    r, l = rho[0], len(a)
    beta = tuple(x+l-i-1 for i, x in enumerate(a))
    ans = 0
    for i, b in enumerate(beta):
        c = b-r
        if c < 0 or c in beta:
            continue
        moved = sorted(beta[:i] + (c,) + beta[i+1:], reverse=True)
        nu = tuple(v for j, x in enumerate(moved) if (v := x-l+j+1) > 0)
        ans += (-1)**sum(c < x < b for x in beta) * chi(nu, rho[1:])
    return ans

def cells(a):
    for i, row in enumerate(a):
        for j in range(1, row+1):
            yield row-j, sum(v >= j for v in a[i+1:])

def low(p):
    return [int(v) for v in reversed(p.all_coeffs())]

types = list(partitions(n, n))
basis = sorted(a for a in types if all(x <= y for x, y in zip(prefixes(a), prefixes(mu))))
assert basis[-1] == mu and lam in basis
X = np.array([[chi(a, r) for r in types] for a in basis], dtype=object)
fac = factorial(n)
weights = [fac // prod(j**m * factorial(m) for j, m in Counter(r).items()) for r in types]

# Clear the power-sum denominators in (2.1) before forming the Schur Gram matrix.
den1 = {j: sp.Poly(1+q**j+q**(2*j), q, domain=sp.ZZ) for j in range(1, n+1)}
dens = [prod((den1[j] for j in r), start=one) for r in types]
D = one
for p in dens:
    D = D.lcm(p)
quot = [low(D.exquo(p)) for p in dens]
gdeg = max(map(len, quot))-1
G = []
for h in range(gdeg+1):
    w = np.array([a * (v[h] if h < len(v) else 0) for a, v in zip(weights, quot)], dtype=object)
    G.append((X[:-1] * w) @ X.T)
assert np.array_equal(G[0], fac * np.eye(len(basis), dtype=object)[:-1])

# Monic Schur coefficient after the normalization (1.1).
lengths = [arm+k*(leg+1) for arm, leg in cells(mu)]
L = [1]
for r in lengths:
    nxt = [0] * (len(L)+r-1)
    for i, x in enumerate(L):
        for j in range(r):
            nxt[i+j] += x
    L = nxt
H = len(L)-1
v = np.zeros((H+1, len(basis)), dtype=object)
v[:, -1] = L
for d in range(H+gdeg+1):
    rhs = np.zeros(len(basis)-1, dtype=object)
    for h in range(max(1, d-H), min(d, gdeg)+1):
        rhs -= G[h] @ v[d-h]
    if d <= H:
        assert all(x % fac == 0 for x in rhs)
        v[d, :-1] = rhs // fac
    else:
        assert not any(rhs), ("nonzero polynomial residual", d)

s = [int(x) for x in v[:, basis.index(lam)]]
nz = [i for i, x in enumerate(s) if x]
print("Gram certificate: lower rows, clearing degree, last checked degree:",
      len(basis)-1, D.degree(), H+gdeg)
print("Normalization q-integers:", lengths)
print("S coefficients from degree 0:", s)
print("Support endpoints:", (nz[0], nz[-1]) if nz else None,
      "positive/negative:", sum(x > 0 for x in s), sum(x < 0 for x in s),
      "reciprocal:", s == s[::-1], "S(1):", sum(s))
print("Factorization:", sp.factor_list(sum(x*q**d for d, x in enumerate(s))))

def d_factors(a):
    return Counter(arm+1+3*leg for arm, leg in cells(a))

mu3 = (7, 5, 4)
delta = d_factors(mu3)
delta.subtract(d_factors(mu))
assert all(e >= 0 for e in delta.values())
print("B=3 multiplier: q^5 times q-integers", sorted(delta.elements()))
```
