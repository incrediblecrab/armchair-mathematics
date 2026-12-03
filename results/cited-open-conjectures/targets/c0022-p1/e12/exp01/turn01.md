```python
from fractions import Fraction
from math import comb
import sympy as s

d, i, t = s.symbols("d i t", integer=True)
# At Hamming distance i, a triple character is negative iff its support
# contains one or three of the i changed coordinates.
p3 = (3*i*(d-i)*(d-i-1) + i*(i-1)*(i-2)) / (d*(d-1)*(d-2))
P = s.factor(i/(3*d) + 2*p3/3)
p = lambda j: P.subs(i, j)
R = s.factor(i**2*p(1)/P)
mu = s.Rational(1, 3) + 3*s.Rational(2, 3)
nu = 3*2*s.Rational(2, 3)
print("mu, nu:", mu, nu)
print("P_1, P_{d-2}, P_{d-1}, P_d:", [s.factor(p(j)) for j in (1, d-2, d-1, d)])

for j in (d-1, d):
    g = s.factor(((d-2)/j)**2*p(j) - p(d-2))
    print("G at", j, "=", g)
    print("numerator at d=15+t:", s.expand(s.fraction(g)[0].subs(d, 15+t)))

lower = (d-8)/(3*d*(d-2))
print("P_{i+1}-P_i minus monotonicity bound:", s.factor(p(i+1)-P-lower))
print("mixed score:", R)
print("scaled consecutive reciprocal-score difference:",
      s.factor(7*(d-1)*(d-2)*i*(i+1)*(1/R - 1/R.subs(i, i+1))))

# Independent rational shell counts, including the first strict reversal.
for n in range(3, 65):
    probs = [
        Fraction(j, 3*n) + Fraction(2*(j*comb(n-j, 2) + comb(j, 3)), 3*comb(n, 3))
        for j in range(n+1)
    ]
    scores = {j: j*j*probs[1]/probs[j] for j in range(1, n+1)}
    assert (scores[n-2] > max(scores[n-1], scores[n])) == (n >= 15)
    assert n <= 8 or all(a < b for a, b in zip(probs, probs[1:]))
    if n in (14, 15, 16, 32, 64):
        print("d =", n, "maximizers =", [j for j in scores if scores[j] == max(scores.values())])
    if n == 15:
        print("d=15 last three (i, P_i, mixed score):",
              [(j, str(probs[j]), str(scores[j])) for j in (13, 14, 15)])

# On Q_d, flipping one coordinate gives adjacency eigenvalue d-2h at
# Fourier weight h. Only h=1 belongs to theta_1.
u = 1 - 2*i/d
assert s.simplify(i*u.subs(i, i-1) + (d-i)*u.subs(i, i+1) - (d-2)*u) == 0
print("actual theta_1 score:", s.factor(i**2*(1-u.subs(i, 1))/(1-u)))
```
