```python
from collections import Counter
from fractions import Fraction
from math import comb, lcm

n = 9
stride = n + 1
rank = n * (n + 1) // 2
den = lcm(*range(1, rank + 1))
parts = [tuple(k for k in range(n, 0, -1) if m & (1 << (k - 1)))
         for m in range(1 << n)]
diagram = [sum(1 << (r * stride + c)
               for r, width in enumerate(p) for c in range(r, r + width))
           for p in parts]
index = {s: i for i, s in enumerate(diagram)}
seed = (parts.index((6, 4, 2)), parts.index((9, 7, 5, 3, 1)))

# Sweep possible cell additions in row-major order. Between any two
# comparable ideals exactly one chain adds their difference in this order.
edges = []
for r in range(n):
    for c in range(r, n):
        b = 1 << (r * stride + c)
        for j, s in enumerate(diagram):
            if s & b and (s ^ b) in index:
                edges.append((index[s ^ b], j))

def geometry(s):
    minima = (s & ~((s << 1) | (s << stride))).bit_count()
    maxima = (s & ~((s >> 1) | (s >> stride))).bit_count()
    reached = s & -s
    while True:
        grown = s & (reached | (reached << 1) | (reached >> 1) |
                     (reached << stride) | (reached >> stride))
        if grown == reached:
            return reached == s, minima, maxima
        reached = grown

signs = {k: Counter() for k in ("nonempty", "connected", "many-corner")}
least_positive = {}
negative = None
seed_value = None
for i in [seed[0]] + [i for i in range(len(parts)) if i != seed[0]]:
    mu = diagram[i]
    targets = [j for j, s in enumerate(diagram) if (s & mu) == mu]
    row_edges = [(a, b) for a, b in edges if (diagram[a] & mu) == mu]
    v = [0] * len(parts)
    v[i] = 1
    scaled = [0] * len(parts)
    for k in range(1, rank - mu.bit_count() + 1):
        w = v.copy()
        for a, b in row_edges:
            w[b] += w[a]
        factor = (den // k) * (1 if k % 2 else -1)
        for j in targets:
            w[j] -= v[j]  # Z - I
            scaled[j] += factor * w[j]
        if k == 1:
            assert all(w[j] == int(i != j) for j in targets)
        v = w
    assert scaled[i] == 0
    for j in targets:
        if j == i:
            continue
        s = diagram[j] ^ mu
        connected, lo, hi = geometry(s)
        many = connected and min(lo, hi) >= 3
        x = scaled[j]
        sign = (x > 0) - (x < 0)
        if not connected:
            assert x == 0
        for group, include in (("nonempty", True), ("connected", connected),
                               ("many-corner", many)):
            if not include:
                continue
            signs[group][sign] += 1
            if x > 0:
                vmin = (x, s.bit_count(), i, j)
                if group not in least_positive or vmin < least_positive[group]:
                    least_positive[group] = vmin
        if sign < 0:
            priority = (not many, s.bit_count(), -min(lo, hi), i, j, x)
            if negative is None or priority < negative:
                negative = priority
        if (i, j) == seed:
            seed_value = x

total = len(parts) + sum(signs["nonempty"].values())
assert total == comb(2*n + 1, n)
print("partitions, intervals including diagonal, common denominator:", len(parts), total, den)
for group, counts in signs.items():
    print(group, "negative/zero/positive:", tuple(counts[k] for k in (-1, 0, 1)))
    if group in least_positive:
        x, area, i, j = least_positive[group]
        print("  least positive:", Fraction(x, den), "mu =", parts[i],
              "lambda =", parts[j], "cells =", area)

# Recompute the certificate by direct strict-containment sums, without the sweep.
def certificate(i, j, expected):
    low, high = diagram[i], diagram[j]
    shapes = [s for s in diagram if (low & s) == low and (s & high) == s]
    pred = [[a for a, u in enumerate(shapes) if u != s and (u & s) == u]
            for s in shapes]
    v = [int(s == low) for s in shapes]
    end = shapes.index(high)
    chains = []
    for _ in range((low ^ high).bit_count()):
        v = [sum(v[a] for a in p) for p in pred]
        chains.append(v[end])
    value = sum(Fraction((-1)**k * z, k + 1) for k, z in enumerate(chains))
    assert value == Fraction(expected, den)
    print("mu =", parts[i], "lambda =", parts[j],
          "(connected, minima, maxima) =", geometry(high ^ low))
    print("strict-chain counts j=1..N:", chains)
    print("linear coefficient:", value)

print("Seed:")
certificate(*seed, seed_value)
if negative is not None:
    print("Negative witness, prioritizing connected many-corner shapes:")
    certificate(*negative[-3:])
else:
    print("No negative entry of log Z. Every coefficient matrix (log Z)^k/k! is nonnegative.")
```
