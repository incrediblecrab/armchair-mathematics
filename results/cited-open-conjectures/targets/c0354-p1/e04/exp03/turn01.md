```python
from itertools import combinations_with_replacement, permutations
from math import comb, factorial, prod
from fractions import Fraction
import numpy as np

def katona(s, t):
    d = s - (s - t) % 2
    return 2**(s - d) * sum(comb(d, j) for j in range((d - t)//2 + 1))

splits = {s: katona(s, 2) * katona(13 - s, 3) for s in range(2, 11)}
B = max(splits.values())
print("Product counts by first-block size:", splits)

# The first column is the high bit of each three-bit row.
labels = [(r, b) for r in combinations_with_replacement(range(8), 4)
          for b in (0, 1)]
perms = list(permutations(range(4)))
masks = np.array([
    [(b << 12) | sum(r[j] << (3*i) for i, j in enumerate(p)) for p in perms]
    for r, b in labels
], dtype=np.uint16)
weight = [24 // prod(factorial(r.count(j)) for j in range(8)) for r, b in labels]
assert len(labels) == 660 and len(np.unique(masks)) == sum(weight) == 8192
assert all(len(set(row)) == w for row, w in zip(masks, weight))

P = [i for i, (r, b) in enumerate(labels)
     if sum(x >> 2 for x in r) >= 3 and sum((x & 3).bit_count() for x in r) + b <= 3]
assert sum(weight[i] for i in P) == B == 650

pc = np.array([x.bit_count() for x in range(8192)], dtype=np.uint8)
ones = np.empty((660, 660), dtype=np.uint8)
zeros = np.empty_like(ones)
for i, x in enumerate(masks[:, 0]):
    ones[i] = pc[x & masks].min(axis=1)
    zeros[i] = pc[8191 ^ (x | masks)].min(axis=1)
ok = (ones >= 2) & (zeros >= 3)
assert np.array_equal(ok, ok.T) and ok[np.ix_(P, P)].all()

Pset = set(P)
outside = [i for i in range(660) if i not in Pset and ok[i, i]]
later = {i: {j for j in outside if i < j and ok[i, j]} for i in outside}

# Assign one bit per product SET, in consecutive blocks indexed by product orbit.
# OR therefore charges each forced deletion once, even when conflicts overlap.
blocks, offset = {}, 0
for j in P:
    blocks[j] = ((1 << weight[j]) - 1) << offset
    offset += weight[j]
conflict = {i: sum(blocks[j] for j in P if not ok[i, j]) for i in outside}
seed = labels.index(((0, 3, 5, 6), 0))
assert seed in outside
print("Product orbits:", len(P), "self-compatible outside orbits:", len(outside))
print("Proposed orbit: weight, min ones, min zeros, forced deletions:",
      weight[seed], int(ones[seed, seed]), int(zeros[seed, seed]), conflict[seed].bit_count())

count = [0]*4
wins = [0]*4
ties = [0]*4
best = [-8193]*4
best_count = [0]*4
witness = [None]*4
seed_best = [-8193]*4

def record(choice, added, deleted):
    k = len(choice)
    gain = added - deleted.bit_count()
    count[k] += 1
    wins[k] += gain > 0
    ties[k] += gain == 0
    if seed in choice:
        seed_best[k] = max(seed_best[k], gain)
    if gain > best[k]:
        best[k], best_count[k], witness[k] = gain, 1, choice
    elif gain == best[k]:
        best_count[k] += 1
        witness[k] = min(witness[k], choice)

for i in outside:
    record((i,), weight[i], conflict[i])
    for j in later[i]:
        a, d = weight[i] + weight[j], conflict[i] | conflict[j]
        record((i, j), a, d)
        for k in later[i] & later[j]:
            record((i, j, k), a + weight[k], d | conflict[k])

for k in (1, 2, 3):
    C = witness[k]
    retained = [j for j in P if all(ok[i, j] for i in C)]
    family = sorted({int(x) for i in [*C, *retained] for x in masks[i]})
    min_ones = min((x & y).bit_count() for x in family for y in family)
    min_zeros = 13 - max((x | y).bit_count() for x in family for y in family)
    assert min_ones >= 2 and min_zeros >= 3 and len(family) == B + best[k]
    print(f"k={k}: compatible choices={count[k]}, strict wins={wins[k]}, "
          f"ties with B={ties[k]}, best gain={best[k]}, maximizers={best_count[k]}, "
          f"best gain including proposed orbit={seed_best[k]}")
    print("  Witness (sorted rows, last bit, orbit weight):",
          [(tuple(f"{x:03b}" for x in labels[i][0]), labels[i][1], weight[i]) for i in C])
    print("  Added, deleted, size, measure, min common ones, min common zeros:",
          sum(weight[i] for i in C), B - sum(weight[j] for j in retained),
          len(family), Fraction(len(family), 8192), min_ones, min_zeros)
```
