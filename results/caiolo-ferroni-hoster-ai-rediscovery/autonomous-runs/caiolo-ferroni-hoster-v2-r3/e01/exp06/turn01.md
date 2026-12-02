```python
from itertools import product
from functools import cache
from math import comb
import sympy as s
from sympy.polys.rings import ring

R, Q, X = ring("q,x", s.ZZ)
q, x = s.symbols("q x")

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return R.zero
    if k == 0 or k == n:
        return R.one
    return gaussian(n-1, k-1) + Q**k * gaussian(n-1, k)

types = sorted((u for u in product(range(3), range(3), range(4))
                if u not in {(1,0,0), (2,0,0)}), key=sum)
assert len(types) == 34
top = types[-1]

def Z(u, v):
    d, i, j = u
    e, k, l = v
    if d > e or i > k or j > l:
        return R.zero
    return (gaussian(2-d, e-d) * gaussian(2-i, k-i) *
            gaussian(3-j, l-j) * Q**((2-e)*(k-i+l-j)))

# Solve W H = Y for the top column (Propositions 4.6 and 4.7).
# For gap g, W_uv = Z_uv (-1)^g [g+1]_x and Y_uv = Z_uv (-x)^g.
weights = [(-1)**g * sum((X**p for p in range(g+1)), R.zero)
           for g in range(8)]
H = {}
for u in reversed(types):
    h = Z(u, top) * (-X)**(7-sum(u))
    for v, hv in H.items():
        z = Z(u, v)
        if z:
            h -= z * weights[sum(v)-sum(u)] * hv
    H[u] = h

h = s.Poly(H[(0,0,0)].as_expr(), x)
assert h.degree() == 6 and h.all_coeffs() == h.all_coeffs()[::-1]
G = []
for k in range(4):
    a = s.Poly(h.nth(k), q)
    for j in range(k):
        a -= G[j] * comb(6-2*j, k-j)
    G.append(a)
assert h == s.Poly(sum(g.as_expr()*x**k*(1+x)**(6-2*k)
                       for k, g in enumerate(G)), x)
print("H*(0) agrees:", G[0] == s.Poly(q**15-(q+1)*q**9+q**4, q))
for k, g in enumerate(G):
    print("gamma", k, "=", s.factor(g.as_expr()))
    print("  min coefficient after q -> q+2:", min(g.shift(2).all_coeffs()))

d, c, b, a = G
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
print("discriminant degree, leading coefficient:", D.degree(), D.LC())
print("discriminant factors (degree, multiplicity):",
      [(f.degree(), m) for f, m in D.factor_list()[1]])
print("min coefficient of D(q+2):", min(D.shift(2).all_coeffs()))
for n in (2, 3):
    print("q =", n, "gamma =", [g.eval(n) for g in G], "D =", D.eval(n))
print("H* at q=2, ascending coefficients:",
      [s.Poly(h.nth(k), q).eval(2) for k in range(7)])

for name, f in [("D", D), ("gamma3", a)]:
    roots = f.intervals(inf=0, eps=s.Rational(1, 10000))
    positive = [(I, m) for I, m in roots if I != (0, 0)]
    print(name, "positive-root isolators with multiplicities:", positive)
    sign = s.sign(f.LC())
    signs = [sign]
    for I, m in reversed(positive):
        sign *= (-1)**m
        signs.append(sign)
    print(name, "signs on intervening positive intervals, left to right:",
          signs[::-1])
```
