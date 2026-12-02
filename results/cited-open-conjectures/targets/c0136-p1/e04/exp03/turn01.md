```python
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod

@cache
def odd(d):
    return prod(range(1, 2*d + 2, 2))  # (2d+1)!!

@cache
def N(g, a):
    """Normalized DVV: N = 24^g g! prod((2a_i+1)!!) <prod tau_{a_i}>_g."""
    n = len(a)
    if g < 0 or 2*g - 2 + n <= 0 or sum(a) != 3*g - 3 + n:
        return 0
    if g == 0:
        return (factorial(n-3) // prod(map(factorial, a))) * prod(map(odd, a))
    if n == 1:
        return odd(a[0])

    d, b = a[0], a[1:]
    total = 0
    for j, e in enumerate(b):
        if d + e >= 1:
            merged = b[:j] + b[j+1:] + (d+e-1,)
            total += (2*e+1) * N(g, tuple(sorted(merged)))

    for r in range(d-1):
        s = d-2-r
        total += 12*g * N(g-1, tuple(sorted(b + (r, s))))
        # Keep the first remaining label on the left instead of dividing by two.
        for mask in range(1, 1 << len(b), 2):
            left = (r,) + tuple(e for j, e in enumerate(b) if mask & (1 << j))
            t = sum(left) + 3 - len(left)
            if t % 3 or not 0 <= t//3 <= g:
                continue
            right = (s,) + tuple(e for j, e in enumerate(b) if not mask & (1 << j))
            u = t//3
            total += comb(g, u) * N(u, tuple(sorted(left))) * N(g-u, tuple(sorted(right)))
    return total

def vp(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v

g, p, a = 23, 13, (6, 6, 6, 52)
assert min(a) >= 2 and sum(a) == 3*g - 3 + len(a)
H = 24**g * factorial(g) * prod(map(odd, a))
num = N(g, a)
K = Fraction(num, H)
h = vp(H, p)
scaled = p**3 * K
print("K =", K)
print("v13(H), v13(N) =", h, vp(num, p))
print("N mod 13^(h-2) =", num % p**(h-2))
print("13^3 K mod 13 =", scaled.numerator * pow(scaled.denominator, -1, p) % p)
q = (2*g)//(p-1)
print("v13(T46) =", q + vp(factorial(q), p))
```
