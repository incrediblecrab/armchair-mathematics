```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, gcd, prod

@cache
def w(d):
    return prod(range(1, 2*d + 2, 2))  # (2d+1)!!

def ordered(ds):
    return tuple(sorted(ds))

@cache
def C(g, ds):
    """24^g g! prod_i (2d_i+1)!! times the labeled descendant integral."""
    n = len(ds)
    if g < 0 or 2*g - 2 + n <= 0 or sum(ds) != 3*g - 3 + n:
        return 0
    if g == 0:
        return (factorial(n-3) // prod(factorial(e) for e in ds)) * prod(map(w, ds))
    if n == 1:
        return w(ds[0])  # one-point formula, paper (16)

    k, rest = ds[0], ds[1:]
    counts = tuple(Counter(rest).items())
    merged = 0
    for e, m in counts:
        if k + e == 0:
            continue
        i = rest.index(e)
        child = ordered(rest[:i] + rest[i+1:] + (k+e-1,))
        merged += m * (2*e+1) * C(g, child)
    if k < 2:
        return merged

    nonsep = sum(C(g-1, ordered(rest + (a, k-2-a))) for a in range(k-1))
    sep = 0
    for js in product(*(range(m+1) for e, m in counts)):
        left = tuple(e for (e, m), j in zip(counts, js) for _ in range(j))
        right = tuple(e for (e, m), j in zip(counts, js) for _ in range(m-j))
        labels = prod(comb(m, j) for (e, m), j in zip(counts, js))
        for a in range(k-1):
            # Top degree on the left determines its genus h.
            h, rem = divmod(sum(left) + a - len(left) + 2, 3)
            if rem or not 0 <= h <= g:
                continue
            b = k-2-a
            sep += (labels * comb(g, h) * C(h, ordered(left + (a,)))
                    * C(g-h, ordered(right + (b,))))
    assert sep % 2 == 0
    return merged + 12*g*nonsep + sep//2

def v7(x):
    assert x > 0
    v = 0
    while x % 7 == 0:
        x //= 7
        v += 1
    return v

g, ds = 22, (3,)*7 + (50,)
assert min(ds) >= 2 and sum(ds) == 3*g - 3 + len(ds)
M = 24**g * factorial(g) * prod(map(w, ds))
c = C(g, ds)
I = Fraction(c, M)
A, B = I.numerator, I.denominator
assert gcd(A, B) == 1 and A*M == B*c and v7(M) == 18

print("C =", c)
print("I =", I)
print("v7(M), v7(C), v7(denom(I)) =", v7(M), v7(c), v7(B))
print("C / 7^v7(C) mod 7 =", (c // 7**v7(c)) % 7)
print("numerator mod 7, denominator unit mod 7 =", A % 7, (B // 7**v7(B)) % 7)
```
