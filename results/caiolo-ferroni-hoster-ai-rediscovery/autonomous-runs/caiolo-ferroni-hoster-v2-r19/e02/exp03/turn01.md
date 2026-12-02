```python
from functools import cache
import sympy as s

q, t, p, x = s.symbols("q t p x")

@cache
def G(d, k):
    if k == 0 or k == d:
        return s.Integer(1)
    return s.expand(G(d-1, k-1) + q**k * G(d-1, k))

N = G(5, 1)
n = G(4, 1) + t  # t = q^4 - number of deleted points
f = {}
for mask in range(16):
    ranks = [j for j in range(1, 5) if mask & (1 << (j-1))]
    prev, count = 0, s.Integer(1)
    for j in ranks:
        count *= n if j == 1 else G(5-prev, j-prev)
        prev = j
    f[mask] = count

def beta(mask):
    return s.expand(sum((-1)**((mask ^ sub).bit_count()) * f[sub]
                        for sub in range(16) if sub & mask == sub))

A = beta(15)
u = [beta(15 ^ (1 << j)) for j in range(3)]
B, C = s.expand(sum(u)), beta(0b1010)
print("A, u1, u2, u3, C:")
for h in [A, *u, C]:
    print(s.collect(h, t))

# Independent check from the defining incidence inverse:
# with R_st=(-x)^d and S_st=(-1)^d the kernel is R^{-1}S,
# so ((xR-S)/(x-1)) H* = R. All proper upper intervals are full PG intervals.
H = [s.Integer(1)]
for d in range(1, 6):
    row = (-x)**d
    for j in range(1, d+1):
        multiplicity = n if (d, j) == (5, 1) else G(d, j)
        row -= multiplicity * (-1)**j * sum(x**i for i in range(j+1)) * H[d-j]
    H.append(s.expand(row))
assert s.expand(H[5] - A*(1+x)**4 - B*x*(1+x)**2 - C*x**2) == 0
print("Direct kernel recurrence agrees identically.")

a, b, v = A.coeff(t), B.coeff(t), B.subs(t, 0)
assert s.expand(A-a*t) == s.expand(B-b*t-v) == 0
gap = s.Poly(b*v - 2*a*C, q)
for h in [a, b, v, C, gap.as_expr()]:
    assert all(c > 0 for c in s.Poly(h, q).coeffs())
assert s.expand(B**2 - 8*A*C - (b*t-v)**2 - 4*t*gap.as_expr()) == 0
print("b =", s.factor(b), " v =", s.factor(v))
print("b*v - 2*a*C =", s.factor(gap.as_expr()))
print("Leading (degree, coefficient) at t=p*q^4:",
      [s.Poly(h.subs(t, p*q**4), q).LT() for h in [A, *u, C]])

for Q in [2, 8, 17, 101]:
    total = int(N.subs(q, Q))
    minimum = total - (Q-1)**4
    kept = max(minimum, total//2)
    sub = {q: Q, t: Q**4-total+kept}
    av, bv, cv = [int(h.subs(sub)) for h in (A, B, C)]
    print("q,N,min,kept =", (Q, total, minimum, kept),
          " gamma =", (av, bv, cv), " Delta =", bv*bv-4*av*cv,
          " R =", s.Rational(4*av*cv, bv*bv))
```
