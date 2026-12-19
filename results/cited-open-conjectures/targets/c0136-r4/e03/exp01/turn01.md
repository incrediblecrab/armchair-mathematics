```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import groupby
from math import comb, factorial, lcm, prod
from sympy import factorint

@cache
def odd(d):
    return prod(range(1, 2*d + 2, 2))  # (2d+1)!!

def splits(groups, i=0, left=(), right=(), weight=1, excess=0):
    if i == len(groups):
        yield left, right, weight, excess
        return
    d, m = groups[i]
    for j in range(m + 1):
        yield from splits(groups, i + 1, left + (d,)*j, right + (d,)*(m-j),
                          weight*comb(m, j), excess + j*(d-1))

@cache
def U(g, ds):
    # 24^g g! prod_i (2d_i+1)!! times the labeled integral.
    n = len(ds)
    assert n and g >= 0 and 2*g-2+n > 0 and sum(ds) == 3*g-3+n
    if g == 0:
        return (factorial(n-3) // prod(factorial(d) for d in ds)) * prod(map(odd, ds))
    if n == 1:
        return odd(ds[0])  # one-point formula
    k, rest = ds[0], ds[1:]
    if k == 1:
        return 3*(2*g+n-3)*U(g, rest)  # dilaton

    groups = tuple((d, sum(1 for _ in run)) for d, run in groupby(rest))
    total = i = 0
    for d, m in groups:
        if k+d >= 1:
            child = tuple(sorted(rest[:i] + rest[i+1:] + (k+d-1,)))
            total += m*(2*d+1)*U(g, child)
        i += m
    if k == 0:
        return total  # string

    for a in range(k-1):
        b = k-2-a
        total += 12*g*U(g-1, tuple(sorted((a, b) + rest)))

    separating = 0
    for left, right, weight, excess in splits(groups):
        # The dimension of the left factor forces 3h = a+2+excess.
        for a in range((-2-excess) % 3, k-1, 3):
            b = k-2-a
            h = (a+2+excess)//3
            if 0 <= h <= g:
                separating += (weight * comb(g, h)
                               * U(h, tuple(sorted((a,) + left)))
                               * U(g-h, tuple(sorted((b,) + right))))
    assert separating % 2 == 0
    return total + separating//2

def integral(g, ds):
    return Fraction(U(g, ds), 24**g * factorial(g) * prod(map(odd, ds)))

def partitions(s, least=1):
    if s == 0:
        yield ()
    for j in range(least, s+1):
        for tail in partitions(s-j, j):
            yield (j,) + tail

def valuation(d, p):
    v = 0
    while d % p == 0:
        v += 1
        d //= p
    return v

assert integral(2, (2, 2, 2)) == Fraction(7, 240)
rows = []
D = 1
for lam in partitions(30):
    ds = tuple(j+1 for j in lam)
    assert min(ds) >= 2 and sum(ds) == 30 + len(ds)
    x = integral(11, ds)
    rows.append((ds, x))
    D = lcm(D, x.denominator)
assert len(rows) == len({ds for ds, _ in rows}) == 5604

predicted = 5**5 * 7**3 * 11**2 * 13 * 17 * 19 * 23
part = D // (2**valuation(D, 2) * 3**valuation(D, 3))
print("tuples:", len(rows), "full LCM:", D, "factorization:", factorint(D))
print("part coprime to 6:", part, "predicted:", predicted, "match:", part == predicted)
for p in sorted(set(map(int, factorint(D))) | {5, 7, 11, 13, 17, 19, 23}):
    if p < 5:
        continue
    hist = Counter(valuation(x.denominator, p) for _, x in rows)
    top = max(hist)
    ds, x = min(((ds, x) for ds, x in rows if valuation(x.denominator, p) == top),
                key=lambda row: (len(row[0]), row[0]))
    print("p:", p, "counts by valuation 0..max:", [hist[j] for j in range(top+1)],
          "maximizer:", ds, "integral:", x)
```
