```python
import sympy as s
from math import prod

q = s.symbols("q")
one = s.Integer(1)
N = 3

def mul(a, b):
    return [s.factor(sum(a[j]*b[i-j] for j in range(i+1))) for i in range(N+1)]

def ratio(b, a):
    r = [one]
    for i in range(1, N+1):
        r.append(s.factor(b[i] - sum(a[j]*r[i-j] for j in range(1, i+1))))
    return r

def power(a, e):
    u = [0] + a[1:]
    u2 = mul(u, u)
    u3 = mul(u2, u)
    return [s.factor(int(i == 0) + e*u[i] + e*(e-1)*u2[i]/2
                     + e*(e-1)*(e-2)*u3[i]/6) for i in range(N+1)]

# x records half-dimension. A is unrestricted unipotent mass:
# number of unipotents divided by the corresponding group order.
def linear_or_unitary(t):
    A = [q**(k*(k-1)//2) / prod(q**j-t**j for j in range(1, k+1))
         for k in range(N+1)]
    # No singleton: the only nonempty allowed partitions are (2), (3).
    B = [one, 0, 1/(q*(q-t)), 1/(q**2*(q-t))]
    return ratio(B, A)

A = [q**(k*k) / prod(q**(2*j)-1 for j in range(1, k+1))
     for k in range(N+1)]
# At each of +/-1: (4), (6), (3,3). For (3,3) the centralizer is
# of order q^4 |Sp_2(q)|. Both rational regular classes are included.
B = [one, 0, 1/q**2, 1/q**3 + 1/(q**5*(q**2-1))]
R = power(ratio(B, A), 2)
for t, e in [(1, (q-3)/2), (-1, (q-1)/2)]:
    R = mul(R, power(linear_or_unitary(t), e))
delta = s.factor(sum(R))  # [x^3] R/(1-x)

# Independent class-mass computation. A derangement can have only one
# primary reciprocal orbit: two nonempty allowed orbits need rank >= 4.
n = (q**3-q)/6
terms = [
    n/(q**3-1), n/(q**3+1),                 # cubics paired; self-dual sextics
    (q-3)/(2*q**2*(q-1)), (q-1)/(2*q**2*(q+1)),  # partition (3)
    2/q**3, 2/(q**5*(q**2-1))               # partitions (6), (3,3)
]
assert s.cancel(delta-sum(terms)) == 0
print("distinct-degree-three mass:", s.factor(sum(terms[:2])))
print("remaining mass:", s.factor(sum(terms[2:])))
print("delta:", delta)
print("limit:", s.limit(delta, q, s.oo))

for v in [3, 5, 7, 9, 11]:
    order = v**9 * prod(v**(2*i)-1 for i in range(1, 4)) // 2
    degree = v**4 * (v**4+v**2+1)
    d = delta.subs(q, v)
    assert (d*order).is_Integer
    print("q, degree, derangements, |PSp6|, delta:", v, degree, d*order, order, d)

for label, expr in [("above 1/3", delta-s.Rational(1, 3)),
                    ("decreasing", -s.diff(delta, q))]:
    num, den = s.fraction(s.factor(expr))
    coeffs = [s.Poly(p, q).shift(3).all_coeffs() for p in (num, den)]
    print(label, "numerator and denominator coefficients at q=3+y:", coeffs)
    assert all(c > 0 for row in coeffs for c in row)
print("infimum minus target:", s.Rational(1, 3)-s.Rational(89, 325))
```
