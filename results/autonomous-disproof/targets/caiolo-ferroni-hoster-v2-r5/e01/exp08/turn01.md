```python
import sympy as sp
from functools import cache

q, s = sp.symbols("q s")
def P(e):
    return sp.Poly(e, q, s, domain=sp.ZZ)

one, zero = P(1), P(0)

@cache
def gaussian(n, k, z):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k-1, z) + P(z**k)*gaussian(n-1, k, z)

# Bit k-1 denotes internal rank k. Descend from the original (3,4)
# but never select ranks 6 or 7 as internal ranks.
@cache
def flags(a, b, mask):
    if not mask:
        return one
    k = mask.bit_length()
    rest = mask ^ (1 << (k-1))
    return sum((gaussian(a, i, q)*gaussian(b, k-i, s)*flags(i, k-i, rest)
                for i in range(max(0, k-b), min(k, a)+1)), zero)

h = [flags(3, 4, m) for m in range(32)]
for bit in (1, 2, 4, 8, 16):
    for m in range(32):
        if m & bit:
            h[m] -= h[m ^ bit]

# Theorem 4.9: H*(x)=(1+x)^5 G(x/(1+x)^2), G=A+B*t+C*t^2.
A, B, C = [sum((h[31 ^ m] for m in range(16)
                if not (m & (m << 1)) and m.bit_count() == k), zero)
           for k in range(3)]
D = B*B - 4*A*C
abc2 = [p.as_expr().subs(s, 2) for p in (A, B, C)]
d2 = sp.Poly(D.as_expr().subs(s, 2), q)
print("s=2: [A,B,C] ascending in t:", abc2)
print("s=2: discriminant:", d2.as_expr())
print("s=2: all real q-root isolators with multiplicities:",
      d2.intervals(eps=sp.Rational(1, 1000)))
print("s=2: D(2) =", d2.eval(2))

def shifted(p):
    return P(p.as_expr().subs({q:q+2, s:s+2}, simultaneous=True))

def summary(p):
    vals = p.coeffs()
    return (p.degree_list(), len(vals), min(vals), p.coeff_monomial(1),
            sum(c < 0 for c in map(int, vals)))

print("bivariate (degrees, #nonzero, min nonzero, constant, #negative):")
for name, p in zip(("A", "B", "C", "D"), (A, B, C, D)):
    print(name, "unshifted", summary(p), "shifted by (2,2)", summary(shifted(p)))
for u, v in ((2,2), (3,2), (2,3), (3,3)):
    print("(q,s) =", (u,v), "[A,B,C,D] =",
          [p.as_expr().subs({q:u, s:v}) for p in (A,B,C,D)])
```
