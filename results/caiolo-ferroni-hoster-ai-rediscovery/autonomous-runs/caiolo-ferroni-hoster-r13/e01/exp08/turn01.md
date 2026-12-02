```python
from collections import Counter
from functools import cache
from math import comb, prod
import sympy as S

@cache
def partitions(mask):
    if not mask:
        return ((),)
    first = mask & -mask
    rest = mask ^ first
    sub = rest
    out = []
    while True:
        out.extend((first | sub,) + p for p in partitions(rest ^ sub))
        if sub == 0:
            return tuple(out)
        sub = (sub - 1) & rest

@cache
def flat_types(n, k):
    full, marked = (1 << n) - 1, (1 << k) - 1
    counts = Counter()
    for Z in range(full + 1):
        z, h = Z.bit_count(), (Z & marked).bit_count()
        if z == 1 and h == 0:
            continue
        for p in partitions(full ^ Z):
            b = len(p)
            if b == n:
                continue
            sizes = tuple(sorted(B.bit_count() for B in p))
            ell = b if z else sum(bool(B & marked) or B.bit_count() > 1 for B in p)
            counts[z, h, sizes, ell] += 1
    return counts

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            c[i+j] += ai * bj
    return c

@cache
def H(n, k, m):
    if n == 0:
        return (1,)
    out = [0] * n
    for (z, h, sizes, ell), count in flat_types(n, k).items():
        b = len(sizes)
        roots = [j for size in sizes for j in range(1, size)]
        if z:
            roots += [(z-1)*(m-1) + h] + [1+i*m for i in range(z-1)]
        assert len(roots) == n-b
        roots.remove(1)  # Divide the lower characteristic polynomial by t-1.
        term = H(b, ell, m)
        for a in roots:
            term = mul(term, (-1, a))  # Sign-twisted reversal gives a*x-1.
        mult = count * m**(n-z-b)
        for i, v in enumerate(term):
            out[i] += mult * v
    assert out == out[::-1]
    assert out[0] == ((n-1)*(m-1)+k) * prod(1+i*m for i in range(n-1))
    return tuple(out)

def gamma(m):
    h = H(7, 3, m)
    g = []
    for i in range(4):
        g.append(h[i] - sum(a*comb(6-2*j, i-j) for j, a in enumerate(g)))
    assert all(h[i] == sum(a*comb(6-2*j, i-j)
                           for j, a in enumerate(g) if j <= i) for i in range(7))
    return g

u, t = S.symbols("u t")  # u = m-2
samples = [gamma(m) for m in range(2, 9)]
g = [S.Poly(S.interpolate(list(enumerate(col)), u), u) for col in zip(*samples)]
assert [p.eval(7) for p in g] == gamma(9)
print("H at m=2, ascending:", H(7, 3, 2))
print("gamma rows, ascending powers of u=m-2:")
for p in g:
    print([p.nth(i) for i in range(7)])

G = sum(p.as_expr()*t**j for j, p in enumerate(g))
D = S.Poly(S.discriminant(G, t), u)
print("discriminant degree, sign at u=0, signs of coefficients:",
      D.degree(), S.sign(D.eval(0)), set(map(S.sign, D.all_coeffs())))
print("discriminant root intervals for u>=0:",
      D.intervals(inf=0, eps=S.Rational(1, 100)))

def uniform_sign(q):
    p = S.Poly(G.subs(t, q), u)
    sign = S.sign(p.nth(0))
    return sign if sign and all(sign*c >= 0 for c in p.all_coeffs()) else 0

probes = sorted({-S.Rational(a, b) for a in range(1, 17) for b in range(1, 33)},
                key=lambda q: (abs(q.p) + q.q, q.q))
positive = [q for q in probes if uniform_sign(q) == 1]
negative = [q for q in probes if uniform_sign(q) == -1]
pair = next(((a, b) for a in positive for b in negative if a < b), None)
print("uniform cubic separators (positive, then negative):", pair)
if pair:
    for q in pair:
        print("t =", q, "ascending coefficients of denominator^3 * G(t):",
              [S.expand(q.q**3 * G.subs(t, q)).coeff(u, i) for i in range(7)])
```
