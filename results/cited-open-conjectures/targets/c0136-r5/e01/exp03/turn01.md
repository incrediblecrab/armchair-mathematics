```python
from functools import cache
from fractions import Fraction
from math import comb, factorial, gcd, prod
from sympy import primerange

@cache
def odd(d):
    return prod(range(1, 2*d + 2, 2))  # (2d+1)!!

def key(ds):
    return tuple(sorted(ds))

@cache
def A(ds):
    # 24^g g! prod_i (2d_i+1)!! times the intersection number.
    n = len(ds)
    g, rem = divmod(sum(ds) - n + 3, 3)
    if rem or g < 0 or 2*g - 2 + n <= 0:
        return 0
    if g == 0:
        return (factorial(n-3) // prod(factorial(b) for b in ds)
                * prod(odd(b) for b in ds))
    d, *tail = ds
    if n == 1:
        return odd(d)
    if d == 1:
        return 3 * (2*g - 2 + len(tail)) * A(tuple(tail))

    v = 0
    for j, b in enumerate(tail):
        if d+b >= 1:
            v += (2*b+1) * A(key(tail[:j] + tail[j+1:] + [d+b-1]))
    for r in range(d-1):
        s = d-2-r
        v += 12*g * A(key(tail + [r, s]))
        # Keep the last marked point on the right, removing DVV's 1/2.
        for mask in range(1 << (len(tail)-1)):
            left, right = [r], [s, tail[-1]]
            for i, b in enumerate(tail[:-1]):
                (left if mask >> i & 1 else right).append(b)
            h, rem = divmod(sum(left) - len(left) + 3, 3)
            if rem == 0 and 0 <= h <= g:
                v += comb(g, h) * A(key(left)) * A(key(right))
    return v

def integral(g, ds):
    assert sum(ds) == 3*g-3+len(ds)
    return Fraction(A(key(ds)), 24**g * factorial(g) * prod(map(odd, ds)))

assert integral(2, (2, 3)) == Fraction(29, 5760)
assert integral(2, (2, 2, 2)) == Fraction(7, 240)

def minkowski_exp(m, p):
    q = m // (p-1)
    e = 0
    while q:
        e += q
        q //= p
    return e

T = prod(int(p)**minkowski_exp(30, int(p)) for p in primerange(2, 32))
assert minkowski_exp(30, 11) == 3

def profiles(total, n, lo=2):
    if n == 1:
        if total >= lo:
            yield (total,)
        return
    for d in range(lo, total//n+1):
        for rest in profiles(total-d, n-1, d):
            yield (d,) + rest

def candidates():
    yield (5, 5, 5, 31)
    for n in range(1, 43):
        for ds in profiles(42+n, n):
            if ds != (5, 5, 5, 31):
                yield ds

G = T
for count, ds in enumerate(candidates(), 1):
    I = integral(15, ds)
    m = T * I
    assert m.denominator == 1
    G = gcd(G, m.numerator)
    if G % 11:
        z = 11**3 * I
        print("profiles tested:", count, "witness:", ds)
        print("I =", I)
        print("denominator / 11^3 =", I.denominator // 11**3)
        print("11^3 I mod 11 =", z.numerator * pow(z.denominator, -1, 11) % 11)
        print("T30 I mod 11 =", m.numerator % 11)
        break
else:
    print("exhausted", count, "profiles; D15 =", T // G)
```
