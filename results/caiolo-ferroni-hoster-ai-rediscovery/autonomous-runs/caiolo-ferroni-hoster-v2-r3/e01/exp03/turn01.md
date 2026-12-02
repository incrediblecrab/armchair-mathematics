```python
import sympy as sp
from functools import cache
from sympy.polys.rings import ring

R, Q, K = ring("q,k", sp.ZZ)
one, zero = R.one, R.zero

@cache
def gaussian(n, j):
    if j == 0 or j == n:
        return one
    return gaussian(n-1, j-1) + Q**j * gaussian(n-1, j)

types = [(i, e) for i in range(5) for e in range(3)]
top = (4, 2)

def Z(u, v):
    i, e = u
    j, f = v
    if i > j or e > f:
        return zero
    return (gaussian(4-i, j-i) * Q**((4-j)*(f-e))
            * (K if (e, f) == (0, 1) else one))

# S = signed zeta, Y = signed reversed zeta. The dual kernel is Y^{-1}S.
# The definition of reduced kernel gives H* = W^{-1}Y, W=(S-xY)/(1-x).
# Thus W_uv = Z_uv (-1)^d (1+x+...+x^d). Solve only the top column.
H = {}
for u in reversed(types):
    gap = 6 - sum(u)
    h = [zero for _ in range(gap+1)]
    h[gap] = (-1)**gap * Z(u, top)
    for v, hv in H.items():
        z = Z(u, v)
        if not z:
            continue
        d = sum(v) - sum(u)
        w = (-1)**d * z
        for n, c in enumerate(hv):
            for m in range(d+1):
                h[n+m] -= w*c
    H[u] = h

h = H[0, 0]
assert h[6] == zero and h[:6] == h[:6][::-1]
assert h[0] == (K-1)*Q**14
assert all(all(j <= 1 for i, j in p) for p in h)
g = [h[0], h[1]-5*h[0], h[2]-3*h[1]+5*h[0]]
q, k = sp.symbols("q k")
D = (g[1]**2 - 4*g[0]*g[2]).as_expr()
for n, p in enumerate(g):
    expr = p.as_expr()
    print("gamma", n, "at k=2:", sp.factor(expr.subs(k, 2)),
          "; slope:", sp.factor(expr.diff(k)))
for q0, k0 in [(2, 2), (2, 3), (3, 2), (3, 4)]:
    at = {q:q0, k:k0}
    print("sample", q0, k0, "h =", [p.as_expr().subs(at) for p in h[:6]],
          "D =", D.subs(at))

# Strip a positive monomial. Seek a coefficientwise sign certificate first
# on the entire quadrant, then on the constrained interval if necessary.
v = min(i for (i, j), c in sp.Poly(D, q, k).terms())
P = sp.cancel(D/q**v)
print("D has common factor q^", v)
a, b = sp.symbols("a b")
for shift in [0, 1, 2]:
    p = sp.Poly(P.subs({q:a+shift, k:b+2}), a, b)
    if min(p.coeffs()) >= 0:
        print("D/q^v at q=a+%d, k=b+2 has nonnegative coefficients" % shift)
        for j in range(3):
            c = sp.Poly(p.as_expr().coeff(b, j), a)
            print("coeff of b^%d, ascending in a:" % j, c.all_coeffs()[::-1])
        break
else:
    p = sp.Poly(P.subs({q:1+a+b, k:2+a}), a, b)
    print("constrained shift q=1+a+b, k=2+a:",
          "terms", len(p.terms()), "min coefficient", min(p.coeffs()),
          "constant", p.coeff_monomial(1))

# Exact integer minimization: a quadratic's minimum is at an endpoint
# or at one of the two integers bracketing its vertex.
A, B, C = sp.Poly(D, k).all_coeffs()
abc = sp.lambdify(q, (A, B, C), "math")
hits = []
count = 0
for q0 in sp.primerange(2, 10001):
    aa, bb, cc = abc(q0)
    candidates = {2, q0+1}
    if aa > 0:
        n = (-bb)//(2*aa)
        candidates.update(i for i in (n, n+1) if 2 <= i <= q0+1)
    val, k0 = min((aa*i*i + bb*i + cc, i) for i in candidates)
    count += q0
    if val < 0:
        hits.append((q0, k0, val))
print("admissible integer pairs covered by sweep:", count,
      "primes with negative D:", len(hits), "first witness:", hits[:1])
if hits:
    q0, k0, _ = hits[0]
    print("witness H*, ascending:", [p.as_expr().subs({q:q0, k:k0}) for p in h[:6]])
```
