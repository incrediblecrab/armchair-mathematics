```python
from functools import cache
from itertools import product
from math import comb
import sympy as S

q = S.symbols("q")
P = lambda e: S.Poly(e, q, domain=S.ZZ)
zero, one, Q = P(0), P(1), P(q)

@cache
def G(n, k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return G(n-1, k-1) + Q**k * G(n-1, k)

top = (2, 2, 4)
types = sorted((v for v in product(range(3), range(3), range(5))
                if sum(v) <= 6), key=sum) + [top]
rank = lambda v: 7 if v == top else sum(v)
assert len(types) == 42

@cache
def Z(u, v):
    s, k, l = u
    t, i, j = v
    if s > t or k > i or l > j:
        return zero
    return G(t,s)*G(i,k)*G(j,l)*Q**((t-s)*(k+l))

# F is the bottom row of A^{-1}; entries are coefficient lists in x over ZZ[q].
# A_uv = Z_uv (-1)^d (1+x+...+x^d), by Proposition 4.6.
F = {}
for v in types:
    r = rank(v)
    f = [zero]*(r+1)
    if r == 0:
        f[0] = one
    for u, fu in F.items():
        z = Z(u, v)
        if z.is_zero:
            continue
        d = r-rank(u)
        for k, c in enumerate(fu):
            term = (-1)**(d+1)*z*c
            for j in range(d+1):
                f[k+j] += term
    F[v] = f

# Proposition 4.7: multiply on the right by B_uv = Z_uv (-x)^d.
h = [zero]*8
for u, fu in F.items():
    d = 7-rank(u)
    z = (-1)**d * Z(u, top)
    for k, c in enumerate(fu):
        h[k+d] += z*c
assert h.pop().is_zero and h == h[::-1]

g = []
for k in range(4):
    g.append(h[k] - sum(g[j]*comb(6-2*j, k-j) for j in range(k)))
a, b, c, d = g  # R(y) = y^3 gamma(1/y) = a y^3 + b y^2 + c y + d
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
assert not D.is_zero
print("gamma coefficients, in ascending gamma index:")
for p in g:
    print(S.factor(p.as_expr()))
print("discriminant degree / leading coefficient:", D.degree(), D.LC())
print("discriminant factorization (degree, multiplicity, factor if small):",
      [(f.degree(), m, f.as_expr() if f.degree() <= 8 else None)
       for f, m in D.factor_list()[1]])
shifted = D.shift(2)
print("D(2+y): coefficient signs, constant:",
      sorted({int(S.sign(i)) for i in shifted.all_coeffs()}), shifted.TC())

roots = D.intervals(eps=S.Rational(1, 100000))
print("all real q-root isolators with multiplicities:", roots)
witness = None
for i in range(len(roots)+1):
    left = roots[i-1][0] if i else None
    right = roots[i][0] if i < len(roots) else None
    sample = ((left[1]+right[0])/2 if left and right else
              left[1]+1 if left else right[0]-1 if right else S.Integer(2))
    sign = S.sign(D.eval(sample))
    print("gap", i, "sample", sample, "sign", sign)
    if sign != -1 or witness is not None:
        continue
    lo = max(2, int(S.floor(left[0])) if left else 2)
    hi = int(S.nextprime(max(lo, int(S.ceiling(left[1]))+1 if left else lo)))
    if right:
        hi = min(hi, int(S.ceiling(right[1])))
    for n in range(lo, hi+1):
        if D.eval(n) < 0 and len(S.factorint(n)) == 1:
            witness = n
            break

print("negative-discriminant prime power:", witness)
for n in dict.fromkeys([2] + ([witness] if witness is not None else [])):
    print("q =", n, "H* ascending =", [p.eval(n) for p in h])
    print("reversed cubic descending =", [p.eval(n) for p in g])
    print("exact discriminant =", D.eval(n))
```
