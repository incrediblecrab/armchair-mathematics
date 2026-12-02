```python
from functools import cache
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R, Q, T = ring("q,t", sp.QQ)
q, t = sp.symbols("q t")
types = sorted(((a, i) for a in range(4) for i in range(4)), key=lambda p: (sum(p), p))

@cache
def gaussian(b, a):
    if a == 0 or a == b:
        return R.one
    return gaussian(b-1, a-1) + Q**a * gaussian(b-1, a)

@cache
def under(lower, upper):
    a, i = lower
    b, j = upper
    if a > b or i > j:
        return R.zero
    n = (R.one, T, T*(T-1)/2)[i] if j == 3 and i < 3 else comb(j, i)
    return gaussian(b, a) * Q**((b-a)*i) * n

@cache
def flags(upper, mask):
    if not mask:
        return R.one
    k = mask.bit_length()
    rest = mask ^ (1 << (k-1))
    return sum((under(p, upper)*flags(p, rest) for p in types if sum(p) == k), R.zero)

h = [flags((3, 3), mask) for mask in range(32)]
for bit in (1, 2, 4, 8, 16):
    for mask in range(32):
        if mask & bit:
            h[mask] -= h[mask ^ bit]
g = [sum((h[31 ^ S] for S in range(16)
          if not (S & (S << 1)) and S.bit_count() == k), R.zero) for k in range(3)]
G = [v.as_expr() for v in g]
D = (g[1]**2 - 4*g[0]*g[2]).as_expr()
for k, v in enumerate(G):
    print("g", k, "=", sp.factor(v))
print("degrees of discriminant in q,t:", sp.Poly(D, q, t).degree_list())

# Independent computation from Definitions 2.4, 2.8 and 3.1.
# Z[p,u] sums zeta over lower flats of type p inside one upper flat of type u.
def direct_check(q0, t0):
    sub = {q:q0, t:t0}
    Z = sp.Matrix([[under(p,u).as_expr().subs(sub) for u in types] for p in types])
    M = Z.inv()
    rank = [sum(p) for p in types]
    gv = [v.subs(sub) for v in G]
    for x in (0, 2, -1, -2, 3, -3):
        Mrev = sp.Matrix(16, 16, lambda a,b:
                         M[a,b]*x**(rank[b]-rank[a]) if M[a,b] else 0)
        C = Mrev*Z  # chi^rev = mu^rev * zeta
        B = sp.Matrix(16, 16, lambda a,b: -1 if a == b else
                      (-1)**(rank[b]-rank[a])*C[a,b]/(x-1) if C[a,b] else 0)
        assert -B.inv()[0,15] == sum(gv[k]*x**k*(1+x)**(5-2*k) for k in range(3))
    print("definition check (q,t), gamma, Delta:", (q0,t0), gv, gv[1]**2-4*gv[0]*gv[2])

direct_check(5, 4)
direct_check(7, 7)

# Try a coefficientwise sign certificate over the entire parameter region.
u, v = sp.symbols("u v")
dpoly = sp.Poly(D, q, t)
eq, et = (min(m[k] for m in dpoly.monoms()) for k in (0,1))
red = sp.cancel(D/(q**eq*t**et))
print("removed positive monomial:", q**eq*t**et)
certified = False
for label, qs, ts in [("independent shifts", 5+u, 4+v),
                       ("feasible cone", 4+u+v, 4+u)]:
    # Accumulate by Horner evaluation to avoid expanding large powers repeatedly.
    pr = sp.Poly(red, t)
    p = sp.Poly(0, u, v)
    tq = sp.Poly(ts, u, v)
    for c in pr.all_coeffs():
        cq = sp.Poly(0, u, v)
        for a in sp.Poly(c, q).all_coeffs():
            cq = cq * sp.Poly(qs, u, v) + a
        p = p*tq + cq
    print(label, "degrees", p.degree_list(), "constant", p.coeff_monomial(1),
          "nonzero coefficients", len(p.terms()), "minimum", min(p.coeffs()),
          "negative count", sum(1 for c in p.coeffs() if c < 0))
    if min(p.coeffs()) > 0 and p.coeff_monomial(1) > 0:
        print("strict positivity certified on this cone")
        certified = True
        break

if not certified:
    hit = False
    for q0 in sp.primerange(5, 3000):
        p = sp.Poly(red.subs(q,q0), t)
        if p.eval(4) > 0 and p.eval(q0) > 0 and not p.count_roots(4, q0):
            continue
        for t0 in range(4, q0+1):
            if p.eval(t0) < 0:
                direct_check(q0, t0)
                print("negative-discriminant witness:", q0, t0)
                hit = True
                break
        if hit:
            break
    if not hit:
        print("no negative-discriminant integer pair for primes below 3000")
```
