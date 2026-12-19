```python
from fractions import Fraction
from functools import cache
from math import factorial, isqrt, prod

@cache
def w(d):
    return prod(range(1, 2*d + 2, 2))  # (2d+1)!!

@cache
def N(ds):
    # DVV (1-22) for N(ds) = I(ds) * product_i (2d_i+1)!!.
    n = len(ds)
    g, rem = divmod(sum(ds) - n + 3, 3)
    if not n or rem or g < 0 or 2*g - 2 + n <= 0:
        return 0
    if g == 0:
        return Fraction(factorial(n-3) * prod(map(w, ds)),
                        prod(map(factorial, ds)))
    if n == 1:
        return Fraction(w(ds[0]), 24**g * factorial(g))

    k, rest = ds[0], ds[1:]
    if k == 1:
        return 3 * (2*g - 2 + len(rest)) * N(rest)

    merge = 0
    for j, v in enumerate(rest):
        if k + v >= 1:
            child = rest[:j] + rest[j+1:] + (k+v-1,)
            merge += (2*v+1) * N(tuple(sorted(child)))
    if k == 0:
        return merge

    boundary = sum(N(tuple(sorted(rest + (a, k-2-a))))
                   for a in range(k-1))
    # Split labelled marks; the dimension determines both component genera.
    for mask in range(1 << len(rest)):
        L = tuple(v for j, v in enumerate(rest) if mask & (1 << j))
        R = tuple(v for j, v in enumerate(rest) if not mask & (1 << j))
        for a in range((len(L)-sum(L)-2) % 3, k-1, 3):
            left = N(tuple(sorted(L + (a,))))
            if left:
                boundary += left * N(tuple(sorted(R + (k-2-a,))))
    return merge + Fraction(boundary, 2)

def integral(ds):
    return Fraction(N(tuple(sorted(ds))), prod(map(w, ds)))

def minkowski(m):
    T = 1
    for p in range(2, m+2):
        if all(p % j for j in range(2, isqrt(p)+1)):
            d = p-1
            while d <= m:
                T *= p**(m//d)
                d *= p
    return T

assert integral((2, 3)) == Fraction(29, 5760)

# Test the suggested witness partition first at each jump.
for g, p, lam in [(12, 7, (9, 9, 9, 2, 2, 2)),
                  (15, 11, (15, 15, 4, 4, 4))]:
    assert sum(lam) == 3*g-3
    ds = tuple(x+1 for x in lam)
    I = integral(ds)
    T = minkowski(2*g)
    m = 2*g//(p-1)
    assert T % p**m == 0 and T % p**(m+1) != 0
    TI = T*I
    assert TI.denominator == 1
    unit = p**m * I
    print(f"(g,p)={(g,p)}, lambda={lam}, d={ds}, I={I}, T={T}, "
          f"T*I mod p={int(TI)%p}, "
          f"p^m*I mod p={unit.numerator * pow(unit.denominator,-1,p) % p}",
          flush=True)
```
