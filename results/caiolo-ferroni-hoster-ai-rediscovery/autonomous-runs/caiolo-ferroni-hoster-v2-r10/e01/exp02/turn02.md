```python
from functools import cache
from math import prod
import sympy as sp

q = sp.symbols("q")
Q = sp.Poly(q, q, domain=sp.ZZ)
one, zero = Q**0, 0*Q

@cache
def C(n, k):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    return C(n-1, k-1) + Q**k*C(n-1, k)

def gamma(m):
    t = Q+1-m
    f = [one]
    for mask in range(1, 32):
        ranks = [k for k in range(1, 6) if mask & (1 << (k-1))]
        k = ranks[0]
        n = C(6,k)-t*C(5,k)+(t-1)*C(4,k)
        f.append(n*prod(C(6-i,j-i) for i,j in zip(ranks,ranks[1:])))
    for bit in (1, 2, 4, 8, 16):
        for mask in range(32):
            if mask & bit:
                f[mask] -= f[mask ^ bit]
    return [sum((f[31 ^ s] for s in range(16)
                 if not (s & (s << 1)) and s.bit_count() == j), zero)
            for j in range(3)]

# G is affine in m. Look for a common point between its roots
# at both endpoints: this would certify the sign for every m.
for m in (2, Q):
    a, b, c = gamma(m)
    W = 3*Q*b - 9*a - Q**2*c  # -9 G(-q/3)
    print("m =", m, "; W =", sp.factor(W.as_expr()))
    for label, p in (("g0", a), ("g2", c), ("W", W)):
        coeff = list(reversed(p.shift(2).all_coeffs()))
        print(label, "degree", p.degree(), "min shifted coeff", min(coeff),
              "constant", coeff[0], "leading", coeff[-1])
    print("W coefficients in q, ascending:", list(reversed(W.all_coeffs())))
    print("W coefficients in q-2, ascending:", list(reversed(W.shift(2).all_coeffs())))
```
