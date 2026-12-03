```python
from fractions import Fraction as Q
from functools import cache
from math import factorial, prod

@cache
def odd(d):
    return prod(range(1, 2*d + 2, 2))  # (2d+1)!!, including (-1)!! = 1

def integral(ds):
    return dvv(tuple(sorted(ds)))

@cache
def dvv(ds):
    n = len(ds)
    g, rem = divmod(sum(ds) - n + 3, 3)
    if rem or g < 0 or 2*g - 2 + n <= 0:
        return Q(0)
    if g == 0:
        return Q(factorial(n - 3), prod(factorial(b) for b in ds))
    if n == 1:
        return Q(1, 24**g * factorial(g))

    d, rest = ds[0], ds[1:]
    if d == 0:
        return sum(integral(rest[:i] + (b-1,) + rest[i+1:])
                   for i, b in enumerate(rest) if b)
    if d == 1:
        return (2*g + n - 3) * integral(rest)

    joins = sum((odd(d+b-1) // odd(b-1)) *
                integral(rest[:i] + (d+b-1,) + rest[i+1:])
                for i, b in enumerate(rest))
    splits = [(tuple(b for i, b in enumerate(rest) if mask >> i & 1),
               tuple(b for i, b in enumerate(rest) if not (mask >> i & 1)))
              for mask in range(1 << len(rest))]
    nodes = Q(0)
    for r in range(d-1):
        s = d-2-r
        term = integral((r, s) + rest)
        for left, right in splits:
            # Dimension fixes each child's genus; for a nonzero product
            # the two genera automatically sum to g.
            a = integral((r,) + left)
            if a:
                term += a * integral((s,) + right)
        nodes += odd(r) * odd(s) * term
    return (joins + nodes/2) / odd(d)

profile = (8, 8, 8, 49)
assert sum(profile) == 3*24 - 3 + len(profile)
x = integral(profile)
unit, v = x.denominator, 0
while unit % 17 == 0:
    unit //= 17
    v += 1
print("profile:", profile, "genus: 24")
print("reduced integral:", x)
print("denominator valuation:", v)
print("numerator mod 17:", x.numerator % 17, "denominator unit mod 17:", unit % 17)
print("scaled residue (17^v * integral) mod 17:",
      x.numerator * pow(unit, -1, 17) % 17)
```
