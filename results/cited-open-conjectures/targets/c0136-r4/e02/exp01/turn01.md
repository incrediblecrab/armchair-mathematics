```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, lcm, prod

@cache
def odd(d):
    return prod(range(1, 2*d + 2, 2))  # (2d+1)!!

@cache
def B(g, ds):
    """24^g g! prod_i (2d_i+1)!! times the labeled correlator."""
    n = len(ds)
    assert 2*g - 2 + n > 0 and sum(ds) == 3*g - 3 + n
    if g == 0:
        return (factorial(n-3) // prod(factorial(x) for x in ds)
                * prod(odd(x) for x in ds))
    if n == 1:
        return odd(ds[0])

    d, rest = ds[0], ds[1:]
    if d == 1:
        return 3 * (2*g - 2 + len(rest)) * B(g, rest)

    groups = tuple(Counter(rest).items())
    join = 0
    for x, m in groups:
        if d + x == 0:
            continue
        i = rest.index(x)
        merged = tuple(sorted(rest[:i] + rest[i+1:] + (d+x-1,)))
        join += m * (2*x+1) * B(g, merged)
    if d == 0:
        return join

    nonsep = sum(B(g-1, tuple(sorted(rest + (a, d-2-a))))
                 for a in range(d-1))
    sep = 0
    for ks in product(*(range(m+1) for x, m in groups)):
        # Top degree on the left forces 3h = a + 2 + sum_left(x-1).
        w = sum(k*(x-1) for k, (x, m) in zip(ks, groups))
        first_a = (-2-w) % 3
        if first_a > d-2:
            continue
        left = tuple(x for k, (x, m) in zip(ks, groups) for _ in range(k))
        right = tuple(x for k, (x, m) in zip(ks, groups) for _ in range(m-k))
        labels = prod(comb(m, k) for k, (x, m) in zip(ks, groups))
        for a in range(first_a, d-1, 3):
            h = (a + 2 + w) // 3
            if 0 <= h <= g:
                b = d-2-a
                sep += (labels * comb(g, h)
                        * B(h, tuple(sorted(left + (a,))))
                        * B(g-h, tuple(sorted(right + (b,)))))
    assert sep % 2 == 0
    return join + 12*g*nonsep + sep//2

def partitions(total, least=1):
    if total == 0:
        yield ()
    for k in range(least, total+1):
        for tail in partitions(total-k, k):
            yield (k,) + tail

def v5(x):
    assert x > 0
    e = 0
    while x % 5 == 0:
        x //= 5
        e += 1
    return e

g = 10
scale = 24**g * factorial(g)
hist = Counter()
witness = {}
D = 1
for parts in partitions(3*g-3):
    ds = tuple(k+1 for k in parts)
    I = Fraction(B(g, ds), scale * prod(odd(x) for x in ds))
    e = v5(I.denominator)
    hist[e] += 1
    D = lcm(D, I.denominator)
    if e not in witness or (len(ds), ds) < (len(witness[e][0]), witness[e][0]):
        witness[e] = ds, I

assert sum(hist.values()) == 3010 and v5(D) == max(hist)
e = max(hist)
ds, I = witness[e]
print("Partitions:", sum(hist.values()))
print("Denominator valuation -> count:", dict(sorted(hist.items())))
print("Exact denominator lcm:", D)
print("Maximum:", e, "attaining tuple:", ds)
print("Reduced fraction:", I)
print("Denominator / 5^maximum:", I.denominator // 5**e)
```
