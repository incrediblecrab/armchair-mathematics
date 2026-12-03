```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, lcm

N = 9
stride = N + 1
cells = [(r, c) for r in range(N) for c in range(r, N)]
bit = {(r, c): 1 << (stride*r + c) for r, c in cells}
diag = sum(bit[r, r] for r in range(N))
parts = [tuple(p for p in range(N, 0, -1) if s & (1 << (p-1)))
         for s in range(1 << N)]
masks = [sum(bit[r, c] for r, p in enumerate(a) for c in range(r, r+p))
         for a in parts]
index = {x: i for i, x in enumerate(masks)}
assert len(index) == 512
D = lcm(*range(1, len(cells)+1))

# Each included pair has a unique path adding its difference in row-major order.
edges = [(index[x ^ b], j) for b in bit.values() for j, x in enumerate(masks)
         if x & b and (x ^ b) in index]

def geometry(x):
    minima = (x & ~((x << 1) | (x << stride))).bit_count()
    maxima = (x & ~((x >> 1) | (x >> stride))).bit_count()
    seen = x & -x
    while True:
        grown = seen | (x & ((seen << 1) | (seen >> 1) |
                             (seen << stride) | (seen >> stride)))
        if grown == seen:
            return minima, maxima, (x & diag).bit_count(), seen == x
        seen = grown

seed = (parts.index((5, 2)), parts.index((8, 6, 5, 3, 1)))
signs = defaultdict(Counter)
smallest_positive = {}
smallest_negative = {}
seed_chains = []

for i, a in enumerate(masks):
    targets = [j for j, x in enumerate(masks) if (a & x) == a and j != i]
    active_edges = [(u, v) for u, v in edges if (masks[u] & a) == a]
    f = [0] * len(parts)
    f[i] = 1
    linear = [0] * len(parts)
    for k in range(1, len(cells)-a.bit_count()+1):
        g = f.copy()
        for u, v in active_edges:
            g[v] += g[u]
        f = [new-old for new, old in zip(g, f)]
        if k == 1:
            assert sum(f) == len(targets) and all(f[j] == 1 for j in targets)
        weight = (1 if k % 2 else -1) * (D // k)
        for j in targets:
            linear[j] += weight * f[j]
        if i == seed[0] and k <= (masks[seed[1]] ^ a).bit_count():
            seed_chains.append(f[seed[1]])

    for j in targets:
        x = masks[j] ^ a
        lo, hi, nd, connected = geometry(x)
        s = linear[j]
        groups = ["all"]
        if lo >= 3 and hi >= 3 and nd >= 2:
            groups.append("target")
            if nd == 2:
                groups.append("target_exactly_two_diagonal")
        for group in groups:
            signs[group][((s > 0) - (s < 0), connected)] += 1
            if s > 0:
                item = (s, x.bit_count(), i, j)
                if group not in smallest_positive or item < smallest_positive[group]:
                    smallest_positive[group] = item
            if s < 0:
                item = (x.bit_count(), i, j, s)
                if group not in smallest_negative or item < smallest_negative[group]:
                    smallest_negative[group] = item
        if (i, j) == seed:
            seed_linear = s

for group, counts in signs.items():
    print(group, "nonempty intervals:", sum(counts.values()),
          "counts by (sign, connected):", dict(sorted(counts.items())))
    if group in smallest_positive:
        s, m, i, j = smallest_positive[group]
        print("  least positive [t]:", Fraction(s, D), "cells:", m,
              "lambda:", parts[j], "mu:", parts[i])

# Independently recover the chain vector from linear extensions, using only
# same-row and same-column comparisons on the actual surviving cells.
def verify(i, j, scaled):
    x = masks[j] ^ masks[i]
    P = [p for p in cells if bit[p] & x]
    m = len(P)
    pred = [sum(1 << h for h, (a, b) in enumerate(P)
                if (a == r and b < c) or (b == c and a < r)) for r, c in P]
    dp = {(0, -1, 0): 1}
    for _ in P:
        nxt = defaultdict(int)
        for (used, last, d), n in dp.items():
            for h, need in enumerate(pred):
                b = 1 << h
                if not (used & b) and (used & need) == need:
                    nxt[used | b, h, d + (last > h)] += n
        dp = nxt
    hist = Counter()
    for (_, _, d), n in dp.items():
        hist[d] += n
    values = [sum(n * comb(t+m-1-d, m) for d, n in hist.items())
              for t in range(m+1)]
    cs = []
    for k in range(m+1):
        cs.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    q = sum(Fraction((-1)**(k-1)*cs[k], k) for k in range(1, m+1))
    assert cs[0] == 0 and cs[1] == 1 and q == Fraction(scaled, D)
    print("lambda:", parts[j], "mu:", parts[i], "cells:", m,
          "(minima,maxima,diagonal,connected):", geometry(x),
          "[t]:", q, "c_1,...,c_m:", cs[1:])
    return cs[1:]

print("Seed:")
assert verify(*seed, seed_linear) == seed_chains
for m, i, j, s in sorted(set(smallest_negative.values())):
    print("Negative certificate:")
    verify(i, j, s)
```
