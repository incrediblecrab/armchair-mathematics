```python
from functools import cache
from math import factorial
import sympy as sp

@cache
def S(a, b):
    if b == a:
        return 1
    if b <= 0 or b > a:
        return 0
    return S(a - 1, b - 1) + b * S(a - 1, b)

def gamma(n):
    beta = []
    for mask in range(64):
        v, prev = 1, 0
        for j in range(1, 7):
            if mask & (1 << (j - 1)):
                v *= S(n - prev, n - j)
                prev = j
        beta.append(v)
    for k in range(6):
        bit = 1 << k
        for mask in range(64):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    g = [0] * 4
    for A in range(32):
        if not (A & (A << 1)):
            g[A.bit_count()] += beta[63 ^ A]
    return g

# Independently apply Definitions 2.4, 2.8 and 3.1. Row i aggregates
# over coarsenings of one rank-i flat; rank 7 has just the top.
def check_definitions(n, g):
    Z = sp.Matrix(8, 8, lambda i, j: 0 if i > j else
                  (1 if j == 7 else S(n - i, n - j)))
    M = Z.inv()
    for x in range(2, 9):
        H = [None] * 7 + [1]
        for i in reversed(range(7)):
            total = 0
            for j in range(i + 1, 8):
                K = (-1)**(j - i) * sum(M[i, k] * Z[k, j] * x**(k - i)
                                          for k in range(i, j + 1))
                total += K * H[j]
            H[i] = total / (x - 1)
        assert H[0] == sum(g[k] * x**k * (1 + x)**(6 - 2*k) for k in range(4))

def differences(v):
    d = []
    while v:
        d.append(v[0])
        v = [b - a for a, b in zip(v, v[1:])]
    return d

rows = [gamma(n) for n in range(8, 21)]
print("Gamma_8 (ascending):", rows[0], flush=True)
for n, g in enumerate(rows, 8):
    check_definitions(n, g)

u = sp.symbols("u")  # n - 8
def interp(v):
    return sp.Poly(sum(sp.Rational(a, factorial(k)) * sp.prod(u-i for i in range(k))
                       for k, a in enumerate(differences(v))), u, domain=sp.QQ)

d, c, b, a = [interp(list(col)) for col in zip(*rows)]  # a*t^3+b*t^2+c*t+d
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
print("degrees of gamma coefficients:", [p.degree() for p in (d,c,b,a)])
print("leading forward differences (12! times leading coefficients):",
      [p.LC()*factorial(12) for p in (d,c,b,a)])
print("discriminant degree, D(8), sign at infinity:", D.degree(), D.eval(0), sp.sign(D.LC()))

# A compact sign certificate, when all forward differences are positive.
for name, p in [("gamma3", a), ("Gamma(-1)", d-c+b-a),
                ("-1000 Gamma(-1/10)", a-10*b+100*c-1000*d), ("Gamma(0)", d)]:
    v = differences([p.eval(i) for i in range(13)])
    print(name, "Delta^0, min, Delta^12, number positive:", v[0], min(v), v[-1], sum(x > 0 for x in map(int,v)))

print("D(n) isolating intervals in n, with multiplicities:",
      [((l+8,r+8),m) for (l,r),m in D.intervals(eps=sp.Rational(1,100))])
print("gamma3 isolating intervals on n>=8:",
      [((l+8,r+8),m) for (l,r),m in a.intervals(inf=0)])
```
