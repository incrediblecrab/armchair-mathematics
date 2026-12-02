```python
import sympy as s
from collections import Counter

x, t, y = s.symbols("x t y")
S = s.Poly(s.cyclotomic_poly(973, x) + s.cyclotomic_poly(1251, x), x)
print("S: degree, leading coefficient, constant =", S.degree(), S.LC(), S.TC())
for q in (5, 3, 11, 17, 19, 23, 31):
    f = S.set_modulus(q)
    g = f.gcd(f.diff())
    print("independent prime, gcd =", q, g.as_expr() if g.degree() <= 16 else ("degree", g.degree()))
    if g.degree() == 0:
        break
else:
    g = S.gcd(S.diff())
    print("rational gcd factorization:", g.factor_list())
f = S.set_modulus(139)
g = f.gcd(f.diff())
print("mod 139 gcd:", g.as_expr() if g.degree() <= 32 else ("degree", g.degree()))

def trace(n):
    f = s.Poly(s.cyclotomic_poly(n, x), x)
    h = f.degree() // 2
    T = s.Poly(t, t)
    a, b = 2*T**0, T
    out = f.nth(h)*T**0
    for j in range(1, h+1):
        out += f.nth(h+j)*b
        a, b = b, T*b-a
    return out

A, B = trace(35), trace(39)
print("A, B =", A.as_expr(), B.as_expr(), sep="\n")
# The discriminant of a degree-d pencil has y-degree at most 2d-2.
# Sample at y=0,-1,... to avoid the degree drop at y=1.
d = A.degree()
v = [(A+j*B).discriminant() for j in range(2*d-1)]
Y = s.Poly(y, y, domain=s.QQ)
basis, D = Y**0, 0*Y
for j in range(len(v)):
    D += v[0]*basis
    basis = (basis*(-Y-j)).mul_ground(s.Rational(1, j+1))
    v = [b-a for a, b in zip(v, v[1:])]
D = D.set_domain(s.ZZ)
assert all(D.eval(j) == (A-j*B).discriminant() for j in (2, 3))
print("Delta coefficients, descending:", D.all_coeffs())

hits, degrees = [], Counter()
for p in s.primerange(14, 998):
    a = D.set_modulus(p)
    b = s.Poly.from_list([int(D.nth(j))*(-1)**j for j in range(D.degree(), -1, -1)], y, modulus=p)
    c = a.gcd(b)
    if c.degree() != 0:
        c = c.gcd(s.Poly.from_dict({(p-1,): 1, (0,): 1}, y, modulus=p))
    degrees[c.degree()] += 1
    if c.degree() != 0:
        hits.append((p, c.as_expr()))
print("screen gcd degree histogram:", dict(degrees))
print("surviving (p, monic gcd):", hits)
```
