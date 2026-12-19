```python
from fractions import Fraction as F
from functools import cache
from collections import Counter
from math import factorial, lcm, prod

target = F(89, 325)

# Rational bounds for log(x) from its atanh series and a geometric tail.
def log_bounds(x, m=5):
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z**(2*k + 1) / (2*k + 1) for k in range(m))
    return lo, lo + 2*z**(2*m + 1) / ((2*m + 1)*(1 - z*z))

lo2, hi2 = log_bounds(F(2))
assert lo2 > F(693, 1000)
for s in (2, 3, 4):
    assert sum(log_bounds(F(2*i, s))[1] / i
               for i in range(s//2 + 1, s + 1)) < F(38, 100)
assert hi2**2 / 2 + hi2 / 5 < F(38, 100)
large_floor = F(693, 1000) - F(2, 200) - F(38, 100) - F(2, 100) - F(1, 199)
print("r >= 100: certified floor and gap:", large_floor, large_floor - target)
assert large_floor > target

# A common denominator makes all finite harmonic sums integer additions.
D = lcm(*range(1, 99**2 + 1))
w = [0] + [D // L for L in range(1, 99**2 + 1)]
exceptions = []
best = None
tested = 0
for r in range(2, 100):
    for s in range(2, r + 1):
        n = s*r
        if n < 5:
            continue
        tested += 1
        products = {i*j for i in range(s//2 + 1, s + 1)
                        for j in range(n//(2*i) + 1, r + 1)}
        assert n in products and n - 1 not in products
        mass = sum(w[L] for L in range(n//2 + 1, n - 1) if L not in products)
        if n % 2 == 0:
            mass += 2*w[n - 1]
        if 325*mass <= 89*D:
            exceptions.append((s, r, F(mass, D)))
        elif best is None or mass < best[0]:
            best = (mass, s, r)

print("unordered finite pairs:", tested)
print("smallest passing long-cycle subtotal:", best[1:], F(best[0], D))
print("exceptions (s, r, long-cycle subtotal):", exceptions, flush=True)

@cache
def partitions(n, least=1):
    if n == 0:
        return ((),)
    return tuple((i,) + tail for i in range(least, n + 1)
                 for tail in partitions(n - i, i))

# On a d-cycle of blocks, the point cycles are d times a partition of b.
@cache
def fixing_types(a, b):
    if a == 0:
        return {()}
    return {tuple(sorted(rest + tuple(d*i for i in p)))
            for d in range(1, a + 1)
            for rest in fixing_types(a - d, b)
            for p in partitions(b)}

for s, r, subtotal in exceptions:
    for a, b in sorted({(s, r), (r, s)}):
        n = a*b
        full = factorial(n)
        fixing = fixing_types(a, b)
        total = deranged = rejected_types = 0
        for p in partitions(n):
            if (n - len(p)) % 2:
                continue
            z = prod(i**m * factorial(m) for i, m in Counter(p).items())
            count = full // z
            total += count
            if p not in fixing:
                deranged += count
                rejected_types += 1
        assert total == full//2
        delta = F(deranged, total)
        assert delta >= subtotal
        print("blocks, size:", (a, b), "rejected even types:", rejected_types,
              "derangements, group order:", (deranged, total),
              "delta:", delta, "gap:", delta - target, flush=True)
```
