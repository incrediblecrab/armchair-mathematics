```python
from functools import cache
from fractions import Fraction
import sympy as sp
from sympy.polys.rings import ring

R, q, s = ring("q,s", sp.ZZ)
one, zero = R.one, R.zero

@cache
def G(field, n, k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    z = (q, s)[field]
    return G(field, n-1, k) + z**(n-k)*G(field, n-1, k-1)

# Bit k-1 selects rank k. dp[m] counts flags by their last flat type.
dp = [{(0, 0): one}]
f = [one]
for m in range(1, 32):
    k = m.bit_length()
    prev = dp[m ^ (1 << (k-1))]
    row = {}
    for b in range(min(k, 3)+1):
        a = k-b
        row[a, b] = sum((v * G(0, 5-i, a-i) * G(1, 3-j, b-j)
                         for (i, j), v in prev.items() if i <= a and j <= b), zero)
    dp.append(row)
    f.append(sum(row.values(), zero))

h = f.copy()
for i in range(5):
    for m in range(32):
        if m & (1 << i):
            h[m] -= h[m ^ (1 << i)]
g = [sum((h[31 ^ S] for S in range(16)
          if not (S & (S << 1)) and S.bit_count() == k), zero)
     for k in range(3)]
D = g[1]**2 - 4*g[0]*g[2]

def value(p, a, b):
    return sum(int(c)*a**i*b**j for (i, j), c in p.items())

for a, b in [(2, 2), (3, 2), (2, 3), (8, 7), (8, 8), (8, 9)]:
    A, B, C = (value(p, a, b) for p in g)
    d = value(D, a, b)
    assert d == B*B - 4*A*C
    print((a, b), "gamma =", (A, B, C), "D =", d, "D/g1^2 =", Fraction(d, B*B))

for name, p in zip(("g0", "g1", "g2", "D"), [*g, D]):
    top = max(i+j for i, j in p)
    print(name, "highest total degree terms (q exponent, s exponent, coefficient):",
          sorted((i, j, int(c)) for (i, j), c in p.items() if i+j == top))

def coefficient_test(name, p):
    by_s = []
    for j in range(max(j for i, j in p)+1):
        col = [int(c) for (i, k), c in p.items() if k == j]
        by_s.append((len(col), min(col, default=0)))
    print(name, "nonzero-coefficient counts and minima by ascending s exponent:", by_s)
    return all(c >= 0 for c in p.values()) and value(p, 1, 1) > 0

def subst(p, Q, S):
    qp = [Q**i for i in range(max(i for i, j in p)+1)]
    spow = [S**j for j in range(max(j for i, j in p)+1)]
    return sum((c * qp[i] * spow[j] for (i, j), c in p.items()), zero)

if not coefficient_test("D(q,s)", D):
    if not coefficient_test("D(2+u,2+v)", subst(D, 2+q, 2+s)):
        coefficient_test("D(2+u+v,2+v)", subst(D, 2+q+s, 2+s))
        coefficient_test("D(2+u,2+u+v)", subst(D, 2+q, 2+q+s))

z = sp.Symbol("z")
for a in (2, 3, 8, 31, 256, 65537):
    coeff = {}
    for (i, j), c in D.items():
        coeff[j] = coeff.get(j, 0) + int(c)*a**i
    p = sp.Poly.from_dict({(j,): c for j, c in coeff.items()}, z, domain=sp.ZZ)
    n = p.count_roots(2, sp.oo)
    print("q =", a, "D(q,2) sign =", sp.sign(p.eval(2)), "roots in [2,infinity) =", n)
    if n:
        print("isolating intervals:", p.intervals(inf=2, eps=sp.Rational(1, 1000)))
```
