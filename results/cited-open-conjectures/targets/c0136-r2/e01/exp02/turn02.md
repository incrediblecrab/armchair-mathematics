```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial, lcm

@cache
def odd_df(n):
    return 1 if n <= 1 else n * odd_df(n - 2)

def bracket(ds):
    return dvv(tuple(sorted(ds)))

@cache
def dvv(ds):
    n = len(ds)
    g, rem = divmod(sum(ds) - n + 3, 3)
    if rem or g < 0 or 2*g - 2 + n <= 0 or not n:
        return Q(0)
    if g == 0:
        value = Q(factorial(n - 3))
        for d in ds:
            value /= factorial(d)
        return value
    if n == 1:
        return Q(1, 24**g * factorial(g))

    d, tail = ds[0], ds[1:]
    counts = Counter(tail)
    if d == 1:
        return (2*g + n - 3) * dvv(tail)
    join = Q(0)
    for e, mult in counts.items():
        if d == 0 and e == 0:
            continue
        j = tail.index(e)
        coeff = 1 if d == 0 else odd_df(2*d + 2*e - 1) // odd_df(2*e - 1)
        join += mult * coeff * bracket(tail[:j] + tail[j+1:] + (d + e - 1,))
    if d == 0:
        return join

    cut = Q(0)
    for a in range(d - 1):
        b = d - 2 - a
        total = bracket((a, b) + tail)
        for chosen in product(*(range(m + 1) for m in counts.values())):
            left, right, ways = [a], [b], 1
            for (e, m), j in zip(counts.items(), chosen):
                left.extend([e] * j)
                right.extend([e] * (m - j))
                ways *= comb(m, j)
            if (sum(left) - len(left)) % 3:
                continue
            total += ways * bracket(left) * bracket(right)
        cut += odd_df(2*a + 1) * odd_df(2*b + 1) * total
    return (join + cut / 2) / odd_df(2*d + 1)

def partitions(s, lo=1):
    if s == 0:
        yield ()
    for v in range(lo, s + 1):
        for rest in partitions(s - v, v):
            yield (v,) + rest

def v5(n):
    e = 0
    while n % 5 == 0:
        n //= 5
        e += 1
    return e

# The positive parts a_i-1 sum to 3g-3. Thus this covers every
# possibly nonzero generator of D_10, up to permutation of marks.
hist, D = Counter(), 1
for parts in partitions(27):
    I = dvv(tuple(v + 1 for v in parts))
    D = lcm(D, I.denominator)
    hist[v5(I.denominator)] += 1
w = dvv((2,)*5 + (23,))
assert w == Q(1397337221, 594406696550400000)
assert sum(hist.values()) == 3010
print("genus 10: denominator-exponent histogram =", sorted(hist.items()))
print("D_10 =", D, "; v5(D_10) =", v5(D))
print("tau_2^5 tau_23 =", w, "; scaled mod 5 =",
      (3125*w).numerator * pow((3125*w).denominator, -1, 5) % 5)
```
