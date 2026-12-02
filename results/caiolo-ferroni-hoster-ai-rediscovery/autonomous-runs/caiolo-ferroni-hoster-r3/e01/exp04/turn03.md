```python
from functools import cache
import sympy as sp

q = sp.symbols("q")
def P(e):
    return sp.Poly(e, q, domain=sp.ZZ)
Q, one, zero = map(P, (q, 1, 0))

@cache
def gaussian(j, i):
    if i == 0 or i == j:
        return one
    return gaussian(j-1, i-1) + Q**i * gaussian(j-1, i)

def gamma(n):
    @cache
    def flags(B, j, mask):
        if not mask:
            return one
        r = mask.bit_length()
        rest = mask ^ (1 << (r-1))
        i = r-1
        f = zero
        if i <= j:
            f += (n if B else 1)*gaussian(j, i)*Q**(j-i)*flags(False, i, rest)
        i = r-2
        if B and 0 <= i < j:
            f += gaussian(j, i)*Q**(2*(j-i))*flags(True, i, rest)
        return f

    beta = [flags(True, 4, m) for m in range(32)]
    for bit in (1, 2, 4, 8, 16):
        for m in range(32):
            if bit & m:
                beta[m] -= beta[m ^ bit]
    return [sum((beta[31 ^ s] for s in range(16)
                 if not (s & (s << 1)) and s.bit_count() == k), zero)
            for k in range(3)]

g2, g3 = gamma(2), gamma(3)
slope = [v-u for u, v in zip(g2, g3)]
for label, v in (("G(q,2)", g2), ("slope in n", slope)):
    for name, f in zip("abc", v):
        print(label, name, "min coeff after q=2+y:", min(f.shift(2).all_coeffs()))

# Look for a single negative argument separating the two gamma roots
# for every layer count, to shorten the all-prime certificate.
for num, den in ((Q-1, 2), (2*Q, 5)):
    print("test z =", -num.as_expr()/den)
    for label, (a, b, c) in (("base", g2), ("slope", slope)):
        f = den*num*b-den**2*a-num**2*c  # -den^2 G(-num/den)
        shifted = f.shift(2).all_coeffs()
        print(label, "q-polynomial ascending coeffs:", list(reversed(f.all_coeffs())))
        print("  degree, min shifted coeff, value at 2:",
              f.degree(), min(shifted), shifted[-1])
```
