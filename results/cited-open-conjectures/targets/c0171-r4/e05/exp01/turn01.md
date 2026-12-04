```python
from fractions import Fraction as F
from math import isqrt
import sympy as sp

# Enclose each algebraic square root between rationals, using integer squares only.
B = 10**12
def sqrt_bounds(n):
    k = isqrt(n * B**2)
    return F(k, B), F(k + int(k*k != n*B**2), B)

L, H = zip(*(sqrt_bounds(n) for n in range(36)))
def floor(x):
    return x.numerator // x.denominator

# g(d) = 1/(sqrt(d)+sqrt(d-1)); A(d) = g(d)^2/2.
glo = {d: 1/(H[d]+H[d-1]) for d in range(2, 36)}
ghi = {d: 1/(L[d]+L[d-1]) for d in range(2, 36)}
long_gain_margin = glo[2] - (2-1/H[2])*ghi[3]
assert long_gain_margin > 0
print("g(2)-(1+delta)g(3) exceeds", F(floor(10**6*long_gain_margin), 10**6))

# A pair's numerator is (sqrt(e)-sqrt(d))^2 / sqrt(de).
pairs = {}
for e in range(2, 36):
    for d in range(2, e+1):
        lo = max(F(0), L[e]-H[d])**2 / (H[d]*H[e])
        hi = (H[e]-L[d])**2 / (L[d]*L[e])
        pairs[d,e] = (2*lo/(ghi[d]**2+ghi[e]**2),
                      2*hi/(glo[d]**2+glo[e]**2))

# 1/(1+delta) = (4+sqrt(2))/7.
print("z  T_bound  maximizing_(d,e)  floor(1000*exact_slack)")
results = []
for z in range(3, 36):
    eligible = {p: v for p,v in pairs.items() if p[1] <= z}
    p = max(eligible, key=lambda p: eligible[p][0])
    kl, kh = eligible[p]
    assert all(kl > v[1] for j,v in eligible.items() if j != p)
    t = floor(L[z]+L[z-1])
    assert t == floor(H[z]+H[z-1])
    ul, uh = 1-1/L[z], 1-1/H[z]
    lo = z-2 - t*uh**2 - kh*uh*(4+H[2])/7
    hi = z-2 - t*ul**2 - kl*ul*(4+L[2])/7
    assert lo > 0 and floor(1000*lo) == floor(1000*hi)
    results.append((z, lo, hi))
    if z >= 21:
        print(z, t, p, floor(1000*lo))
remaining = [v for v in results if v[0] >= 21]
worst = min(remaining, key=lambda v: v[1])
assert all(worst[2] < v[1] for v in remaining if v != worst)
print("least finite slack on [21,35] at z =", worst[0])

# Exact polynomial certificates for the continuous range.
r, x, h, q = sp.symbols("r x h q")
P = 11*(1+r*r) - 80*r*(1-r)**2
y = r-sp.Rational(3,10)
assert sp.expand(P - (sp.Rational(23,100)+y+(123-80*r)*y**2)) == 0
# On [0,1], 123-80r >= 43, and 43*y^2+y >= -1/172.
print("lower bound on 11*(1+r^2)-80*r*(1-r)^2:", F(23,100)-F(1,172))

Q = sp.cancel(h*(h*h-2 - 2*h*(1-1/h)**2 - q*h*h*(1-1/h)))
# q = 11*(4+sqrt(2))/70. Replacing it by an upper bound lowers Q for h>=6.
qhi = F(23,27)
assert 11*(4+H[2])/70 < qhi
cert = sp.Poly(Q.subs({h: x+6, q: sp.Rational(23,27)}), x)
assert all(c > 0 for c in cert.all_coeffs())
print("h times large-z slack exceeds, at x=h-6:", cert.as_expr())
```
