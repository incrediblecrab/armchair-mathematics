```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import chain, product
from math import comb, factorial, gcd, prod
from sympy import primerange

@cache
def odd_df(k):
    return prod(range(k, 0, -2))

def canon(ds):
    return tuple(sorted(ds))

@cache
def dvv(g, ds):
    n = len(ds)
    if g < 0 or 2*g - 2 + n <= 0 or sum(ds) != 3*g - 3 + n:
        return Q(0)
    if g == 0:
        return Q(factorial(n-3), prod(factorial(d) for d in ds))
    if n == 1:
        return Q(1, 24**g * factorial(g))

    d, rest = ds[0], ds[1:]
    counts = Counter(rest)
    if d == 1:
        return (2*g - 2 + len(rest)) * dvv(g, rest)

    merged = Q(0)
    for e, mult in counts.items():
        if d == e == 0:
            continue
        j = rest.index(e)
        child = canon(rest[:j] + rest[j+1:] + (d+e-1,))
        weight = odd_df(2*d+2*e-1) // odd_df(2*e-1)
        merged += mult * weight * dvv(g, child)
    if d == 0:
        return merged

    boundary = Q(0)
    groups = tuple(counts.items())
    for a in range(d-1):
        b = d-2-a
        term = dvv(g-1, canon(rest + (a, b)))
        for take in product(*(range(m+1) for _, m in groups)):
            left = tuple(e for (e, _), k in zip(groups, take) for _ in range(k))
            h, rem = divmod(a + sum(left) + 2 - len(left), 3)
            if rem or not 0 <= h <= g or 2*h-2 + len(left)+1 <= 0:
                continue
            right = tuple(e for (e, m), k in zip(groups, take) for _ in range(m-k))
            ways = prod(comb(m, k) for (_, m), k in zip(groups, take))
            term += ways * dvv(h, canon((a,) + left)) * dvv(g-h, canon((b,) + right))
        boundary += odd_df(2*a+1) * odd_df(2*b+1) * term
    return (merged + boundary/2) / odd_df(2*d+1)

def partitions(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, n+1):
        for tail in partitions(n-k, k):
            yield (k,) + tail

T = 1
for p in primerange(2, 38):
    step = p-1
    while step <= 36:
        T *= p**(36//step)
        step *= p

assert dvv(2, (2, 2, 2)) == Q(7, 240)
first = (5, 5, 5, 36)
G = T
for count, lam in enumerate(chain([first], (v for v in partitions(51) if v != first)), 1):
    ds = tuple(k+1 for k in lam)
    assert sum(ds) == 3*18-3+len(ds)
    I = dvv(18, ds)
    scaled = T * I
    assert scaled.denominator == 1
    G = gcd(G, scaled.numerator)
    if G % 13:
        unit = 13**3 * I
        print("partitions tested:", count, "lambda:", lam, "exponents:", ds)
        print("I =", I)
        print("T_36 =", T, "T_36*I =", scaled, "running gcd =", G)
        print("T_36*I mod 13 =", scaled.numerator % 13)
        print("13^3*I mod 13 =", unit.numerator * pow(unit.denominator, -1, 13) % 13)
        break
else:
    print("exhausted:", count, "final gcd:", G, "D_18:", T//G)
```
