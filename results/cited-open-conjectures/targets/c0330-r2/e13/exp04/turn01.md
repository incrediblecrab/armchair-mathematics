```python
from itertools import combinations
from math import comb

# A = 0..10 is the planted K11, S = A + {b,c}, X = 13..23.
A = (1 << 11) - 1
S = (1 << 13) - 1
b, c = 1 << 11, 1 << 12
ten = [sum(1 << v for v in C) for C in combinations(range(13), 10)]

a8 = 3 * 2**3 - 2
benchmark = comb(10, 2) + 10 * 22 + 22 - 22 // a8
cap = benchmark - 1 - 8 * 13
base = comb(11, 2) + 11 * 10

# Check the repair condition used for pruning: every target edge lies
# in a K12, so its endpoints need a common K10 before addition.
centers = set(range(10))
blocks = [centers | {i, i + 1} for i in range(10, 17)]
edges = [(i, j) for i, j in combinations(range(18), 2)
         if i < 10 or j == i + 1]
assert all(any(i in K and j in K for K in blocks) for i, j in edges)

before = [0] * (cap - base + 1)
surviving_types = 0
min_lower_bound = float("inf")
types = budget_types = 0
weight_sum = 0

# Enumerate all graphs on S modulo permutations of A, keeping b,c distinct.
for both in range(12):
    for only_b in range(12 - both):
        for only_c in range(12 - both - only_b):
            nb = (1 << (both + only_b)) - 1
            nc = ((1 << both) - 1) | (((1 << only_c) - 1) << (both + only_b))
            weight = comb(11, both) * comb(11 - both, only_b) * comb(11 - both - only_b, only_c)
            for bc in (0, 1):
                types += 1
                weight_sum += weight
                h = nb.bit_count() + nc.bit_count() + bc
                ds = (nb.bit_count() + bc, nc.bit_count() + bc)

                # If d_S(v)<9, v lies in no K10 of S. Pick a nonneighbor
                # a in A. A common K10 for va contains at most one twin,
                # so v needs at least 9 core neighbors. Its required X
                # edges are extra: none can count among a row's forced ten.
                lower = base + h + sum(max(0, 9 - d) for d in ds)
                min_lower_bound = min(min_lower_bound, lower)
                surviving_types += int(lower <= cap)
                if base + h > cap:
                    continue
                budget_types += 1

                # Count all labeled cores before that repair prune, counting
                # each X neighborhood once even if it contains several K10s.
                rows = set()
                for K in ten:
                    if K & b and K & A & ~nb:
                        continue
                    if K & c and K & A & ~nc:
                        continue
                    if K & b and K & c and not bc:
                        continue
                    rest = S ^ K
                    t = rest
                    while True:
                        rows.add(K | t)
                        if not t:
                            break
                        t = (t - 1) & rest
                row_counts = [sum(R.bit_count() == 10 + j for R in rows) for j in range(4)]
                lim = cap - base - h
                ways = [1] + [0] * lim
                for _ in range(11):
                    ways = [sum(ways[i-j] * row_counts[j] for j in range(min(3, i) + 1))
                            for i in range(lim + 1)]
                for i, count in enumerate(ways):
                    for j in range(lim - i + 1):
                        before[h + i + j] += weight * count * comb(55, j)

assert weight_sum == 2**23
print("a8, benchmark, core cap:", a8, benchmark, cap)
print("S types, types within baseline budget:", types, budget_types)
print("Labeled cores with fixed A and all eleven row-clique conditions:", sum(before))
print("Counts by core size:", dict(zip(range(base, cap + 1), before)))
print("Minimum necessary core-edge lower bound:", min_lower_bound)
print("S types surviving the necessary common-K10 repair bound:", surviving_types)
```
