```python
from functools import cache
import sympy as s
from sympy.polys.rings import ring

R, Q, X = ring("q,x", s.ZZ)
q = s.Symbol("q")
top = (4, 4)
types = sorted(((i, j) for i in range(5) for j in range(5) if i+j < 6),
               key=sum) + [top]

def rank(v):
    return 6 if v == top else sum(v)

@cache
def gaussian(n, k, e):
    if k < 0 or k > n:
        return R.zero
    if k == 0 or k == n:
        return R.one
    return gaussian(n-1, k-1, e) + Q**(e*k)*gaussian(n-1, k, e)

def below(u, v):
    return gaussian(v[0], u[0], 1)*gaussian(v[1], u[1], 2)

# Solve the top column of C H = Z(-x), with C_uu = 1.
Cfactor = [(-1)**d * sum(X**k for k in range(d+1)) for d in range(7)]
H = {}
for u in reversed(types):
    h = below(u, top)*(-X)**(6-rank(u))
    for v, hv in H.items():
        if u[0] <= v[0] and u[1] <= v[1]:
            h -= below(u, v)*Cfactor[rank(v)-rank(u)]*hv
    H[u] = h

P = H[0, 0]
def xcoeff(j):
    return sum((n*Q**i for (i, k), n in P.items() if k == j), R.zero)

a = xcoeff(0)
b = xcoeff(1) - 5*a
c = xcoeff(2) - 10*a - 3*b
assert P == a*(1+X)**5 + b*X*(1+X)**3 + c*X**2*(1+X)

A, B, C, D = [s.Poly(f.as_expr(), q, domain=s.ZZ)
              for f in (a, b, c, b*b-4*a*c)]
for name, f in zip("abc", (A, B, C)):
    print(name, "=", s.factor(f.as_expr()))
print("D coefficients, descending:", D.all_coeffs())
print("D(q+2): degree, minimum coefficient, constant =",
      D.degree(), min(D.shift(2).all_coeffs()), D.eval(2))

roots = D.intervals(eps=s.Rational(1, 100000))
print("All real roots of D (isolating intervals, multiplicities):", roots)
bounds = [ab for ab, mult in roots]
samples = ([bounds[0][0]-1] +
           [(left[1]+right[0])/2 for left, right in zip(bounds, bounds[1:])] +
           [bounds[-1][1]+1]) if roots else [s.Integer(2)]
print("Signs in successive gaps:", [s.sign(D.eval(t)) for t in samples])
for n in (2, 3, 4):
    print("q, a, b, c, D:", n, *(f.eval(n) for f in (A, B, C, D)))
```
