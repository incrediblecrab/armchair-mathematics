```python
from fractions import Fraction
from functools import cache
from itertools import groupby, product
from math import comb, factorial, gcd, prod
from sympy import primerange

@cache
def odd(d):
    return prod(range(1, 2*d + 2, 2))  # (2d+1)!!

@cache
def W(g, ds):
    # 24^g g! prod_i (2d_i+1)!! times the labeled descendant integral.
    n = len(ds)
    assert sum(ds) == 3*g - 3 + n
    if g == 0:
        return (factorial(n-3) // prod(factorial(d) for d in ds)) * prod(map(odd, ds))
    if n == 1:
        return odd(ds[0])  # paper, equation (16)
    k, R = ds[0], ds[1:]
    if k == 1:
        return 3 * (2*g - 2 + len(R)) * W(g, R)

    ans = 0
    j = 0
    for d, group in groupby(R):
        m = sum(1 for _ in group)
        if k + d >= 1:
            child = tuple(sorted(R[:j] + R[j+1:] + (k+d-1,)))
            ans += m * (2*d+1) * W(g, child)
        j += m
    if k == 0:
        return ans

    for a in range((k-2)//2 + 1):
        b = k-2-a
        ans += 12*g * (1 if a == b else 2) * W(g-1, tuple(sorted(R+(a,b))))

    # Anchor one labeled mark on the left: this cancels DVV's split factor 1/2.
    groups = [(d, len(tuple(xs))) for d, xs in groupby(R[1:])]
    for counts in product(*(range(m+1) for d, m in groups)):
        L = (R[0],) + tuple(d for (d,m),c in zip(groups,counts) for _ in range(c))
        H = tuple(d for (d,m),c in zip(groups,counts) for _ in range(m-c))
        mult = prod(comb(m,c) for (d,m),c in zip(groups,counts))
        offset = sum(L) + 2 - len(L)
        for a in range((-offset) % 3, k-1, 3):
            h = (a + offset)//3
            if 0 <= h <= g:
                b = k-2-a
                ans += (mult * comb(g,h) * W(h, tuple(sorted(L+(a,))))
                        * W(g-h, tuple(sorted(H+(b,)))))
    return ans

def integral(g, ds):
    return Fraction(W(g, ds), 24**g * factorial(g) * prod(map(odd, ds)))

assert integral(2, (2,3)) == Fraction(29,5760)
assert integral(2, (2,2,2)) == Fraction(7,240)

def minkowski(m):
    T = 1
    for p in primerange(2, m+2):
        t = m//(p-1)
        while t:
            T *= p**t
            t //= p
    return T

def partitions(total, length, lo=1):
    if length == 1:
        if total >= lo:
            yield (total,)
        return
    for b in range(total//length, lo-1, -1):
        for rest in partitions(total-b, length-1, b):
            yield (b,) + rest

def test(g, p, first_length, expected_count):
    q = 2*g//(p-1)
    T = minkowski(2*g)
    assert T % p**q == 0 and T % p**(q+1) != 0
    G, count = T, 0
    total = 3*g-3
    for n in (*range(first_length, total+1), *range(1, first_length)):
        for b in partitions(total, n):
            ds = tuple(x+1 for x in b)
            I = integral(g, ds)
            scaled = T*I
            assert scaled.denominator == 1
            G = gcd(G, scaled.numerator)
            count += 1
            if scaled.numerator % p:
                print("WITNESS", (g,p), "tuple", ds, "I", I,
                      "T*I mod p", scaled.numerator % p, "T", T,
                      "denominator exponent", q, "tuples tested", count, flush=True)
                return
    assert count == expected_count
    print("EXHAUSTIVE", (g,p), "count", count, "T", T, "G", G, "D_g", T//G, flush=True)

test(12, 7, 5, 10143)
test(15, 11, 4, 53174)
```
