```python
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod

@cache
def odd_df(d):
    return prod(range(1, 2*d + 2, 2))  # (2d+1)!!

@cache
def N(ds):
    """24^g g! prod((2d_i+1)!!) times the labelled integral; ds sorted."""
    n = len(ds)
    g, rem = divmod(sum(ds) - n + 3, 3)
    assert rem == 0 and g >= 0 and 2*g - 2 + n > 0
    if g == 0:
        return (factorial(n-3) // prod(factorial(d) for d in ds)
                * prod(odd_df(d) for d in ds))
    if n == 1:
        return odd_df(ds[0])

    k, tail = ds[0], ds[1:]
    total = 0
    for d in set(tail):
        if k + d >= 1:
            rest = list(tail)
            rest.remove(d)
            rest.append(k + d - 1)
            total += tail.count(d) * (2*d + 1) * N(tuple(sorted(rest)))
    if k < 2:
        return total

    for a in range(k-1):
        b = k - 2 - a
        total += 12*g * N(tuple(sorted(tail + (a, b))))

    # Fix one labelled tail mark on the left to cancel the ordered-split 1/2.
    free = tail[1:]
    groups = [(d, free.count(d)) for d in sorted(set(free))]
    for counts in product(*(range(m+1) for _, m in groups)):
        left, right, mult = [tail[0]], [], 1
        for (d, m), c in zip(groups, counts):
            left.extend([d]*c)
            right.extend([d]*(m-c))
            mult *= comb(m, c)
        offset = sum(left) - len(left) + 2
        for a in range((-offset) % 3, k-1, 3):
            h = (a + offset) // 3
            if 0 <= h <= g:
                b = k - 2 - a
                total += (mult * comb(g, h)
                          * N(tuple(sorted(left + [a])))
                          * N(tuple(sorted(right + [b]))))
    return total

def v13(x):
    assert x > 0
    v = 0
    while x % 13 == 0:
        x //= 13
        v += 1
    return v

g = 18
for ds in [(6, 6, 6, 37), (8, 8, 8, 11, 11, 11)]:
    assert min(ds) >= 2 and sum(ds) == 3*g - 3 + len(ds)
    C = 24**g * factorial(g) * prod(odd_df(d) for d in ds)
    num = N(ds)
    I = Fraction(num, C)
    v = v13(C)
    print("tuple:", ds, "exact I:", I)
    print("v13(C), v13(N):", v, v13(num),
          "N mod 13^(v13(C)-2):", num % 13**(v-2), flush=True)
    if v13(I.denominator) >= 3:
        scaled = 13**3 * I
        assert scaled.denominator % 13 != 0  # Holmes's upper bound
        print("13^3 I mod 169:",
              scaled.numerator * pow(scaled.denominator, -1, 169) % 169)
        break
```
