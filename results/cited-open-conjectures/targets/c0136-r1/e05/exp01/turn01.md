```python
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial

@cache
def C(g, m, r):
    # <tau_0^r tau_2^m tau_d>_g, with d fixed by dimension.
    d = 3*g - 2 - m + r
    if d < 0:
        return Q(0)
    if g == 0:
        return Q(factorial(m + r - 2), 2**m * factorial(d))
    if r:
        # String on a zero; dilaton on any tau_2 lowered to tau_1.
        return (C(g, m, r-1)
                + (m * (2*g + r + m - 3) * C(g, m-1, r-1) if m else 0))
    if m == 0:
        return Q(1, 24**g * factorial(g))

    # Differentiate F_01 = F_00^2/2 + (epsilon^2/12) F_0000
    # at m labeled tau_2's and one distinguished tau_(d+1).
    # In the product, the factor without the distinguished mark has
    # two zeros, genus h, and exactly j=3h-1 twos by dimension.
    rhs = C(g-1, m, 4) / 12
    for h in range(1, min(g, (m+1)//3) + 1):
        j = 3*h - 1
        rhs += comb(m, j) * C(h, j-1, 2) * C(g-h, m-j, 2)

    # Dilaton makes the left side (2g+m) C(g,m,1).
    # String then isolates C(g,m,0).
    return rhs / (2*g + m) - m * (2*g + m - 2) * C(g, m-1, 0)

def v5(n):
    assert n > 0
    e = 0
    while n % 5 == 0:
        n //= 5
        e += 1
    return e

def residue(q, modulus):
    return q.numerator * pow(q.denominator, -1, modulus) % modulus

assert C(2, 1, 0) == Q(29, 5760)
for g in range(1, 50):
    for m in range(3*g - 1):
        C(g, m, 0)

A = [C(50, m, 0) for m in range(147)]
E = [v5(a.denominator) for a in A]
assert E[:36] == [
    12,12,12,12,13,14,12,15,15,16,17,17,18,18,18,19,19,20,
    20,21,22,22,23,22,24,25,25,22,22,21,21,21,20,20,19,19]
assert [residue(5**25 * A[m], 5) for m in (25, 26)] == [2, 2]

R = [residue(5**31 * a, 5**6) for a in A]
hits = [m for m in range(36, 147) if R[m]]
print("Indices tested: 36..146; zero residues:", 111 - len(hits))
print("Denominator exponents from m=36 through 146:", E[36:])
print("Full-family maximum:", max(E), "at", [m for m, e in enumerate(E) if e == max(E)])
if hits:
    m = hits[0]
    print("First nonzero: m =", m, "distinguished exponent =", 148-m)
    print("Reduced A_m =", A[m])
    print("Denominator exponent =", E[m], "; 5^31 A_m mod 5^6 =", R[m])
else:
    print("All 111 residues are zero; 5^25 A_25 mod 5 =", residue(5**25 * A[25], 5))
```
