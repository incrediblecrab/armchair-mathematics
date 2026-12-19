```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial, lcm, prod

@cache
def df(n):
    return prod(range(1, n + 1, 2))  # includes (-1)!! = 1

@cache
def I(g, d):
    n = len(d)
    if g < 0 or 2*g - 2 + n <= 0 or sum(d) != 3*g - 3 + n:
        return Q(0)
    if g == 0:
        return Q(factorial(n - 3), prod(factorial(j) for j in d))
    if n == 1:
        return Q(1, 24**g * factorial(g))

    k, r = d[0], d[1:]
    groups = tuple(Counter(r).items())
    if k == 1:
        return (2*g + n - 3) * I(g, r)

    total = Q(0)
    for j, m in groups:
        if j == 0:
            continue
        i = r.index(j)
        merged = tuple(sorted(r[:i] + r[i+1:] + (k+j-1,)))
        coeff = df(2*(k+j)-1) // df(2*j-1)
        total += m * coeff * I(g, merged)
    if k == 0:
        return total  # string equation

    cuts = [Q(0) for _ in range(k-1)]
    for a in range(k-1):
        b = k-2-a
        cuts[a] = I(g-1, tuple(sorted(r + (a, b))))

    for counts in product(*(range(m+1) for _, m in groups)):
        weight = sum((j-1)*c for (j, _), c in zip(groups, counts))
        # Dimension on the left forces 3h = weight + a + 2.
        first_a = (-weight-2) % 3
        if first_a > k-2:
            continue
        left = tuple(j for (j, _), c in zip(groups, counts) for _ in range(c))
        right = tuple(j for (j, m), c in zip(groups, counts) for _ in range(m-c))
        multiplicity = prod(comb(m, c) for (_, m), c in zip(groups, counts))
        for a in range(first_a, k-1, 3):
            h = (weight+a+2)//3
            b = k-2-a
            cuts[a] += (multiplicity * I(h, tuple(sorted(left + (a,))))
                        * I(g-h, tuple(sorted(right + (b,)))))

    total += sum(df(2*a+1)*df(2*(k-2-a)+1)*cut
                 for a, cut in enumerate(cuts)) / 2
    return total / df(2*k+1)

def partitions(s, lo=1):
    if s == 0:
        yield ()
        return
    for j in range(lo, s+1):
        for tail in partitions(s-j, j):
            yield (j,) + tail

def v5(d):
    assert d > 0
    e = 0
    while d % 5 == 0:
        d //= 5
        e += 1
    return e

assert I(2, (2, 3)) == Q(29, 5760)
assert I(2, (2, 2, 2)) == Q(7, 240)

hist = Counter()
witness = {}
D = 1
for lam in partitions(27):
    d = tuple(j+1 for j in lam)
    x = I(10, d)
    assert x > 0
    e = v5(x.denominator)
    hist[e] += 1
    D = lcm(D, x.denominator)
    if e not in witness or (len(d), d) < (len(witness[e][0]), witness[e][0]):
        witness[e] = (d, x)

assert sum(hist.values()) == 3010
e = max(hist)
assert v5(D) == e
d, x = witness[e]
unit = 5**e * x
print("histogram:", {i: hist[i] for i in range(max(6, e)+1)})
print("total:", sum(hist.values()), "D_10:", D, "v5(D_10):", e)
print("maximizing exponents:", d, "integral:", x)
print("5^e I mod 5:", unit.numerator * pow(unit.denominator, -1, 5) % 5)
```
