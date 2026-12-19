```python
from functools import cache
from math import comb, factorial, prod
from fractions import Fraction

@cache
def odd(d):
    return prod(range(1, 2*d + 2, 2))

def C(g, ds):
    return 24**g * factorial(g) * prod(odd(d) for d in ds)

@cache
def N(g, ds):
    # N = C times the labelled descendant; ds is sorted.
    n = len(ds)
    assert n and g >= 0 and sum(ds) == 3*g - 3 + n
    if g == 0:
        return factorial(n-3) * prod(odd(d) for d in ds) // prod(factorial(d) for d in ds)
    if n == 1:
        return odd(ds[0])
    k, rest = ds[0], ds[1:]
    if k == 1:
        return 3 * (2*g - 2 + len(rest)) * N(g, rest)

    total = 0
    for j, d in enumerate(rest):
        if j and rest[j-1] == d:
            continue
        if k+d > 0:
            merged = tuple(sorted(rest[:j] + rest[j+1:] + (k+d-1,)))
            total += rest.count(d) * (2*d+1) * N(g, merged)
    if k < 2:
        return total

    for a in range(k-1):
        b = k-2-a
        total += 12*g * N(g-1, tuple(sorted((a, b) + rest)))

    # Fix one labelled mark on the left instead of dividing ordered splits by two.
    tail = rest[1:]
    for mask in range(1 << len(tail)):
        left = rest[:1] + tuple(d for i, d in enumerate(tail) if mask >> i & 1)
        right = tuple(d for i, d in enumerate(tail) if not (mask >> i & 1))
        offset = sum(left) - len(left) + 2
        for a in range((-offset) % 3, k-1, 3):
            h = (offset + a) // 3
            if 0 <= h <= g:
                b = k-2-a
                total += (comb(g, h) * N(h, tuple(sorted(left + (a,))))
                          * N(g-h, tuple(sorted(right + (b,)))))
    return total

def integral(g, ds):
    return Fraction(N(g, ds), C(g, ds))

def v11(x):
    assert x > 0
    v = 0
    while x % 11 == 0:
        x //= 11
        v += 1
    return v

assert integral(2, (2, 3)) == Fraction(29, 5760)
assert integral(2, (2, 2, 2)) == Fraction(7, 240)

for ds in [(5, 5, 5, 16, 16, 16), (5, 5, 5, 5, 42)]:
    I = integral(20, ds)
    c = v11(C(20, ds))
    v = v11(I.numerator) - v11(I.denominator)
    print("tuple:", ds, "\nI:", I, "\nv11(C):", c,
          "\nN mod 11^(c-3):", N(20, ds) % 11**(c-3), "\nv11(I):", v)
    if v == -4:
        unit = 11**4 * I
        print("11^4 I mod 11:", unit.numerator * pow(unit.denominator, -1, 11) % 11)
    if v <= -4:
        break
```
