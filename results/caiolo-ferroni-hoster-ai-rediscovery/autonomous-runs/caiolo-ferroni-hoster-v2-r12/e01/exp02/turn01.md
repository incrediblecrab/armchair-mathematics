```python
from functools import cache
from math import comb
import sympy as sp

@cache
def flags(kind, j, mask):
    if not mask:
        return 1
    k = mask.bit_length()  # largest requested rank
    rest = mask ^ (1 << (k - 1))
    singles = comb(j, k) * flags("S", k, rest)
    if kind == "S":
        return singles
    whole = comb(j, k - 1) * flags("W", k - 1, rest) if k >= 2 else 0
    return 2**k * singles + whole

def gamma(n):
    beta = [flags("W", n, mask) for mask in range(64)]
    for bit in (1, 2, 4, 8, 16, 32):
        for mask in range(64):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    return tuple(sum(beta[63 ^ s] for s in range(32)
                     if not (s & (s << 1)) and s.bit_count() == k)
                 for k in range(4))

rows = [gamma(n) for n in range(7, 14)]
print("n, coefficients of G in ascending powers:")
for n, row in enumerate(rows, 7):
    print(n, row)

z = sp.symbols("z")  # n - 7
def interpolate(values):
    values = list(values)
    basis = sp.Poly(1, z, domain=sp.QQ)
    p = sp.Poly(0, z, domain=sp.QQ)
    for k in range(len(values)):
        p += values[0] * basis
        values = [b - a for a, b in zip(values, values[1:])]
        basis = (basis * sp.Poly(z-k, z)).mul_ground(sp.Rational(1, k+1))
    return p

a, b, c, d = map(interpolate, zip(*rows))
disc = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
print("disc degree, constant, leading, min shifted coefficient:",
      disc.degree(), disc.eval(0), disc.LC(), min(disc.all_coeffs()))
print("isolators for disc roots in z >= 0 (with multiplicities):",
      disc.intervals(inf=0, eps=sp.Rational(1, 1000)))
print("min shifted coefficient of each gamma coefficient:",
      [min(p.all_coeffs()) for p in (a, b, c, d)])

# Look for a short certificate separating the three roots for all parameters.
for y in (-10, -1):
    p = a*y**3 + b*y**2 + c*y + d
    print("y, Q_7(y), min and max coefficients of Q_{7+z}(y):",
          y, p.eval(0), min(p.all_coeffs()), max(p.all_coeffs()))
```
