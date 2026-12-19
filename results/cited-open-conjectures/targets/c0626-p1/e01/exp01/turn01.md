```python
from collections import Counter
from math import comb, prod

m, n = 4, 8
M = 4*n - m
I = range(1, 2**m)

def splits(s):
    for a in range(s + 1):
        for b in range(s - a + 1):
            for c in range(s - a - b + 1):
                yield a, b, c, s - a - b - c

# A selected core has zero H-coordinate exactly when its indicator
# is the evaluation vector of u. Keep its actual length and cyclic sum.
core = Counter()
for u in range(2**m):
    support = [v for v in I if (u & v).bit_count() % 2]
    w = sum(1 if v.bit_count() == 1 else n//2 for v in support)
    core[u.bit_count(), len(support), w % n] += 1

counts = {cap: [0]*(m + 1) for cap in splits(M)}
for (j, h, w), multiplicity in core.items():
    L = 3*n - h
    unused = list(splits(M - L))
    for x, y, z, t in splits(L):
        if (y + t) % 2 or (w + x + y + 2*z + (n//2)*t) % n:
            continue
        take = (x, y, z, t)
        for extra in unused:
            cap = tuple(a + b for a, b in zip(take, extra))
            ways = prod(comb(a, b) for a, b in zip(cap, take))
            counts[cap][j] += multiplicity * ways

assert len(counts) == comb(M + 3, 3)
minimum = min(map(sum, counts.values()))
best = [cap for cap, row in counts.items() if sum(row) == minimum]
print("core (j, length, cyclic residue): multiplicity =", dict(sorted(core.items())))
print("capacities tested:", len(counts))
print("capacities with N24=0:", sum(not any(row) for row in counts.values()))
print("minimum indexed N24:", minimum, "attained by", len(best), "capacities")
print("first minimizers and counts by j:", [(c, counts[c]) for c in best[:12]])
print("capacities still uncovered after each j:",
      [sum(not any(row[:j+1]) for row in counts.values()) for j in range(m+1)])
```
