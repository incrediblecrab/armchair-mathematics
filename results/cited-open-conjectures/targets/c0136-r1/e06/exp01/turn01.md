```python
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial

A = {}
Z = Q(0)

@cache
def E(g, z, u, m, d=-1):
    """<tau_0^z tau_1^u tau_2^m [tau_d]>_g; d=-1 omits the mark."""
    n = z + u + m + (d >= 0)
    if 2*g - 2 + n <= 0 or u + 2*m + max(d, 0) != 3*g - 3 + n:
        return Z
    if g == 0:
        return Q(factorial(n-3), 2**m * factorial(max(d, 0)))
    if g == 1 and n == 1:
        return Q(1, 24)
    if d == 0:
        return E(g, z+1, u, m)
    if d == 1:
        return E(g, z, u+1, m)
    if u:
        return (2*g - 3 + n) * E(g, z, u-1, m, d)
    if z:
        result = m * E(g, z-1, 1, m-1, d) if m else Z
        if d >= 2:
            result += E(g, z-1, 0, m, d-1)
        return result
    return A[g, m if d >= 2 else m-1]

# First KdV: differentiate U_t1 = U U_x + U_xxx/12, U = F_xx,
# at the marks S = (2^m, b). The empty genus-zero U_x factor moves
# to the left, leaving (2g+m)<tau_0^2 S>_g.
for g in range(2, 51):
    for m in range(3*g - 3):
        b = 3*g - m
        rhs = E(g-1, 5, 0, m, b) / 12
        for h in range(1, g):
            for z in (2, 3):
                j = 3*h - 3 + z
                if j <= m:
                    rhs += (comb(m, j) * E(h, z, 0, j)
                            * E(g-h, 5-z, 0, m-j, b))
        # Two strings: subtract all terms except both hits on b.
        lower = (m * (E(g, 1, 1, m-1, b) + E(g, 0, 1, m-1, b-1))
                 if m else Z)
        A[g, m] = rhs / (2*g + m) - lower
    assert A[g, 0] == Q(1, 24**g * factorial(g))
assert A[2, 1] == Q(29, 5760) and A[2, 2] == Q(7, 240)

def I(m):
    r, d = m + 1, 146 - m
    H = E(49, 2, 0, r, d) / 2
    # Fix the labeled d on the right; the two orientations cancel 1/2.
    for h in range(1, 50):
        j = 3*h - 2
        if j <= r:
            H += comb(r, j) * E(h, 1, 0, j) * E(50-h, 1, 0, r-j, d)
    return (15*A[50, m+2] - (2*d+1)*(2*d+3)*A[50, m+1] - H) / (35*r)

def v5(n):
    assert n != 0
    e = 0
    while n % 5 == 0:
        n //= 5
        e += 1
    return e

hits = []
order = [24, *range(25, 144), *range(24)]
assert sorted(order) == list(range(144))
for m in order:
    q = I(m)
    assert q > 0
    scaled = 5**31 * q
    assert scaled.denominator % 5 != 0
    residue = scaled.numerator * pow(scaled.denominator, -1, 5**6) % 5**6
    valuation = v5(q.numerator) - v5(q.denominator)
    assert bool(residue) == (valuation < -25)
    if residue:
        hits.append((m, 146-m, q, valuation, residue))

if hits:
    for m, d, q, valuation, residue in hits:
        print(f"g=50, profile=(2^{m},3,{d}), I={q}, v5={valuation}, "
              f"5^31 I mod 5^6={residue}")
else:
    print("Family excluded: 5^31 I_m = 0 mod 5^6 for all 144 indices.")
```
