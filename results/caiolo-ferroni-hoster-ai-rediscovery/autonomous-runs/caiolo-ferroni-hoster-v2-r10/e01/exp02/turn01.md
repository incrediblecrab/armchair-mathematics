```python
from functools import cache
from math import prod
import sympy as sp

q = sp.symbols("q")
def P(f):
    return sp.Poly(f, q, domain=sp.ZZ)

Q, zero, one = P(q), P(0), P(1)

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k-1) + Q**k * gaussian(n-1, k)

def gamma(m):
    t = Q + 1 - m
    N = [gaussian(6,k) - t*gaussian(5,k) + (t-1)*gaussian(4,k)
         for k in range(6)]
    flags = [one]
    for mask in range(1,32):
        ranks = [k for k in range(1,6) if mask & (1 << (k-1))]
        flags.append(N[ranks[0]] * prod(gaussian(6-i,j-i)
                                         for i,j in zip(ranks,ranks[1:])))
    beta = flags.copy()
    for bit in (1,2,4,8,16):
        for mask in range(32):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    return [sum((beta[31 ^ S] for S in range(16)
                 if not (S & (S << 1)) and S.bit_count() == j), zero)
            for j in range(3)]

# Each gamma coefficient is affine in m; interpolate at 2 and 3.
a = gamma(2)
b = [v-u for u,v in zip(a,gamma(3))]
assert gamma(Q) == [u+(Q-2)*v for u,v in zip(a,b)]
for j in range(3):
    print("g", j, ": base =", sp.factor(a[j].as_expr()),
          "; slope =", sp.factor(b[j].as_expr()))

# D = d[0] + (m-2)*d[1] + (m-2)^2*d[2].
d = [a[1]**2 - 4*a[0]*a[2],
     2*a[1]*b[1] - 4*(a[0]*b[2]+a[2]*b[0]),
     b[1]**2 - 4*b[0]*b[2]]
common = sp.polys.polytools.terms_gcd(d[0].as_expr())
for i,f in enumerate(d):
    co = list(reversed(f.shift(2).all_coeffs()))
    print("d", i, "degree", f.degree(), "min coefficient in q-2", min(co),
          "constant", co[0], "negative coefficient indices",
          [k for k,c in enumerate(co) if c < 0])
    mult = min(k[0] for k,c in f.terms())
    print("  coefficients in q, ascending from power", mult, ":",
          list(reversed(f.all_coeffs()))[mult:])

for prime in (2,3,5,11):
    for m in sorted({2,prime}):
        g = [int((u+(m-2)*v).eval(prime)) for u,v in zip(a,b)]
        print("q,m =", prime,m, "gamma =", g, "D =", g[1]**2-4*g[0]*g[2])
```
