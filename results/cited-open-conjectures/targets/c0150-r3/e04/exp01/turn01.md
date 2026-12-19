```python
from functools import cache
from math import comb, factorial
from fractions import Fraction

A = (0, 4, 8, 16, 17)
B = (1, 2, 10, 14, 18)
D = 18
N = D + 1
colors = range(N)
one = (1,) + (0,) * D
zero = (0,) * N

def mul(a, b):
    out = [0] * N
    for i, x in enumerate(a):
        if x:
            for j in range(N - i):
                out[i + j] += x * b[j]
    return tuple(out)

def shift(a, c):
    return (0,) * c + a[:N - c]

@cache
def leaf_choices(c, n):
    if n == 0:
        return one
    if n == 1:
        return tuple(int(k != c) for k in colors)
    half = leaf_choices(c, n // 2)
    square = mul(half, half)
    return mul(square, leaf_choices(c, 1)) if n % 2 else square

def exclude_equal(rows):
    total = tuple(map(sum, zip(*rows)))
    return tuple(tuple(x - y for x, y in zip(total, row)) for row in rows)

@cache
def arm(n, long, positive_only):
    if not long:
        rows = [shift(leaf_choices(c, n), c) for c in colors]
        if positive_only:
            rows[0] = zero
        return exclude_equal(rows)
    short = arm(n, False, positive_only)
    return exclude_equal([shift(short[c], c) for c in colors])

def stable_prefix(t, longs, shorts, positive_only=False):
    arms = ([arm(t + a, True, positive_only) for a in longs]
            + [arm(t + b, False, positive_only) for b in shorts])
    rows = []
    for h in colors:
        row = shift(one, h)
        for branch in arms:
            row = mul(row, branch[h])
        rows.append(row)
    return tuple(map(sum, zip(*rows)))

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    while out and not out[-1]:
        out.pop()
    return out

print("offset power sums 1..5:", [[sum(x**j for x in side)
      for j in range(1, 6)] for side in (A, B)])
print("offset binomial moment gaps 0..5:", [
    sum(comb(a, j) for a in A) - sum(comb(b, j) for b in B)
    for j in range(6)])

# No color >18 can contribute. Check whether a zero parent contributes
# at t=8; deleting added leaves then gives the same exclusion for t>8.
for L, S in ((A, B), (B, A)):
    full = stable_prefix(8, L, S)
    positive = stable_prefix(8, L, S, True)
    print("t=8, long offsets", L, "prefix:", full,
          "colorings through weight 18 with a zero parent:", sum(full) - sum(positive))

# For positive parents, choosing k positive leaves at an arm gives a
# factor binom(t+offset,k). At weight <=18, total k<=18. Thus 19
# consecutive evaluations determine every coefficient polynomial exactly.
ts = range(8, 27)
left = [stable_prefix(t, A, B) for t in ts]
right = [stable_prefix(t, B, A) for t in ts]
for d in colors:
    gap = newton([a[d] - b[d] for a, b in zip(left, right)])
    if gap:
        print("weight", d, "gap in basis binom(t-8,j):", gap)
for name, rows in (("A long", left), ("B long", right)):
    p = newton([row[D] for row in rows])
    print(name, "weight-18 coefficients in basis binom(t-8,j):", p,
          "leading coefficient:", Fraction(p[-1], factorial(len(p) - 1)))
```
