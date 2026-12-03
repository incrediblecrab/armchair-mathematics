```python
from itertools import permutations
from math import comb, factorial
import sympy as sp

D, B = 17, 4
fixed = (0, 1, 3, 6)

def U(n):
    # Newton identities for the factors 1 + z*(h + (n-h)*t) in (8.1).
    e = [[1, 0, 0, 0, 0]]
    s = [[]] + [
        [comb(k, p) * sum(h**(k-p) * (n-h)**p for h in range(1, n))
         for p in range(min(B, k) + 1)]
        for k in range(1, D + 1)
    ]
    for k in range(1, D + 1):
        row = []
        for p in range(B + 1):
            v = sum((-1)**(j-1) * s[j][q] * e[k-j][p-q]
                    for j in range(1, k + 1)
                    for q in range(min(p, j) + 1))
            assert v % k == 0
            row.append(v // k)
        e.append(row)
    return {(k, p): v for k, row in enumerate(e)
            for p, v in enumerate(row) if v}

def mul(f, g):
    out = {}
    for (k, p), a in f.items():
        for (l, q), b in g.items():
            if k + l <= D and p + q <= B:
                key = (k+l, p+q)
                out[key] = out.get(key, 0) + a*b
    return out

u = [U(n) for n in range(46)]
cof = []
for i in range(5):
    rows = [r for r in range(5) if r != i]
    c = {}
    for perm in permutations(fixed):
        inversions = sum(a > b for h, a in enumerate(perm) for b in perm[h+1:])
        sign = (-1)**(i + 4 + inversions)
        f = {(0, 0): 1}
        for r, j in zip(rows, perm):
            f = mul(f, u[r+j])
        for key, v in f.items():
            c[key] = c.get(key, 0) + sign*v
    cof.append(c)

def C(n):
    return sum(v * u[n+i].get((D-k, B-p), 0)
               for i, c in enumerate(cof) for (k, p), v in c.items())

def V(n):
    return 540*n*(n-1)*(n-3)*(n-6)

# Each power sum of order j has degree <= j+1 in n (Faulhaber),
# so Newton's identities give deg_n [z^k t^p]U_n <= 2k.
# Only one determinant column varies: deg C <= 34 on n >= 7.
# Thus 35 exact agreements certify the identity without assuming degree 14.
raw = {n: C(n) for n in range(7, 42)}
y = sp.symbols("y")  # y = N-7
diffs = [sp.Rational(raw[n], V(n)) for n in range(7, 22)]
newton = []
while diffs:
    newton.append(diffs[0])
    diffs = [b-a for a, b in zip(diffs, diffs[1:])]

F = sp.Poly(sum(c * sp.prod(y-j for j in range(k)) / factorial(k)
                for k, c in enumerate(newton)), y, domain=sp.QQ)
assert F.degree() + 4 <= 34
assert all(V(n) * F.eval(n-7) == v for n, v in raw.items())
den, numerator = F.clear_denoms(convert=True)
print("C(7), V(7), F(0):", raw[7], V(7), F.eval(0))
print("degree, leading coefficient of F, leading coefficient of C:",
      F.degree(), F.LC(), 540*F.LC())
print("F(y) denominator:", den)
print("numerator coefficients in ascending powers of y=N-7:",
      numerator.all_coeffs()[::-1])
print("real roots on N >= 7:", F.count_roots(0, sp.oo))
print("isolating intervals in N, with multiplicities:",
      [((a+7, b+7), m) for ((a, b), m) in F.intervals(eps=sp.Rational(1, 1000))])
```
