```python
import sympy as s
from itertools import product

x, y, z, u = s.symbols("x y z u")
cases = []
for name, k, divisors in [
    ("xy", y, [y]),
    ("xy2", y, [y]),
    ("x2y", y**2, [y, y**2]),
    ("parabolic", y, [y]),
    ("mixed", y**2-1, [y+1, y-1, y**2-1]),
]:
    for P, a in product([x, x**2], divisors):
        cases.append((name, P, a, k))
for P in [x**2-y, (x**2-y)**2]:
    cases.append(("parabolic", P, y-1, y-1))

def poly(f):
    return s.Poly(f, x, y, u, domain=s.QQ)

for name, P, a, k in cases:
    T = z-P
    if name == "xy":
        X, Y = x+T*y, y+T*(x+T*y)
    elif name == "xy2":
        X, Y = x+T*y, y+T*(x+T*y)**2
    elif name == "x2y":
        X, Y = x+T*y**2, y+T*(x+T*y**2)
    elif name == "mixed":
        X = x+T*(y**2-1)
        Y = y+T*(X**2-1)
    else:
        X, Y = x+T*y, y+2*T*(x+T*y)-T**2

    # Compare the original E with a second word fixing y (hence a).
    E = T+P.xreplace({x:X, y:Y})
    Efix = T+P.xreplace({x:x+k*T})
    assert s.Poly(E-Efix, z, x, y).is_zero

    # A Bezout certificate for the exact reduced gradient-test basis [1].
    G = poly(Efix.subs(z,a*u)).exquo(poly(a))
    W = poly(x+k*(a*u-P))
    assert W.diff(x)*G.diff(u)-W.diff(u)*G.diff(x) == poly(1)
    print(name, "P =", P, "a =", a, "GB = [1]; alternative completion fixes a")
print("certified coordinates:", len(cases))
```
