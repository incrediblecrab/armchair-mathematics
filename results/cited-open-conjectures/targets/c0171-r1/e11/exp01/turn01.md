```python
import sympy as s
from math import isqrt

# u = sqrt(1+1/q)-1, q = d_x-1. The recovered weight at x,
# divided by a_x, is u times the sum of its effective neighbor weights.
u, t = s.symbols("u t", positive=True)
q = s.symbols("q", positive=True)
qu = 1 / (u * (2 + u))
assert s.cancel(qu * u - 1 / (2 + u)) == 0
print("First-pass recovery factor: q*u = 1/(2+u) < 1/2.")
print("Unarmed factor when effective weights <= 1/sqrt(2):",
      "1/(sqrt(2)*(2+u)) < 1/(2*sqrt(2)).")

# A changed block neighbor of an armed root has old degree >= 3
# after the first pass. The half-cross-term weight is at most
# (1/sqrt(3)+1/sqrt(2))/2. Certify the bound with rational squares.
b3, b2 = s.Rational(29, 50), s.Rational(18, 25)
assert 3*b3**2 > 1 and 2*b2**2 > 1
assert (b3+b2)/2 == s.Rational(13, 20)

# One arm neighbor of weight <= 1, plus q-1 block neighbors.
A = (13*q + 7) * (s.sqrt(1 + 1/q) - 1) / 20
H = 13*q + 7
# A < 3/8 iff sqrt(1+1/q) < 1 + 15/(2H); both sides positive.
P = s.cancel(4*q*H**2 * ((1 + 15/(2*H))**2 - (1 + 1/q)))
Pshift = s.Poly(P.subs(q, 2+t), t)
assert all(c > 0 for c in Pshift.all_coeffs())
print("Armed square-comparison numerator at q=2+t:", Pshift.as_expr())

Au = s.cancel((13*qu + 7)*u/20)
D = s.Poly(s.cancel(20*(2+u)**2*s.diff(Au, u)), u)
assert all(c > 0 for c in D.all_coeffs())
print("Armed envelope decreases with q: maximum at q=2 =", A.subs(q, 2),
      "; limit =", Au.subs(u, 0))
print("Squared threshold gaps, (3/8)^2 - (1/(2 sqrt(2)))^2 and 1/7 - (3/8)^2:",
      s.Rational(9,64)-s.Rational(1,8), s.Rational(1,7)-s.Rational(9,64))

# Universal even-path remnant: G-v is an even path, hence |G| is odd.
# Q=|G|-2R is the sum of (1/sqrt(i)-1/sqrt(j))^2 over edges.
# At most two path end edges, at most 2d internal mismatches, and
# d edges from v to vertices now of degree 2 or 3.
S = 10**6
def reciprocal_interval(d):
    lo = isqrt(S*S // d)
    return lo, lo + int(d*lo*lo != S*S)

def F_upper(i, j):  # integer numerator, denominator S^2
    li, hi = reciprocal_interval(i)
    lj, hj = reciprocal_interval(j)
    return max(abs(hi-lj), abs(hj-li))**2

print("Even-path remnant: d, certified Q upper (thousandths), lower on |G|-2rad")
for d in range(2, 8):
    B = 2*F_upper(1,3) + 2*d*F_upper(2,3) + d*max(F_upper(d,j) for j in (2,3))
    upper = (1000*B + S*S-1)//(S*S)
    # A spanning tree extending the d-star has at least d leaves:
    # at least d-2 vertices miss its diameter, so 2rad <= |G|-d+2.
    lower = max(1, d-2)
    assert upper < 1000*lower
    print(d, upper, lower)
```
