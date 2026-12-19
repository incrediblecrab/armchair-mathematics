```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

# Drop the symmetry restriction, but keep the same P, Q and degree floor.
# Columns 0..8 denote Q vertices 11..19; singletons 20..23 cannot lose edges.
caps = (9, 9, 9, 2, 2, 2, 2, 2, 2)
options = {b: [s for k in range(b + 1) for s in combinations(range(9), k)]
           for b in (1, 3)}

# Use vertices 1 and 3 in the two original P triangles. For each ordered
# pair of distinct surviving targets in T, verify the exterior and barrier.
for i, j in permutations(range(11, 14), 2):
    matching = ((1, i), (3, j), (0, 2), (4, 5), (6, 7), (8, 9))
    covered = {v for e in matching for v in e}
    t, = set(range(11, 14)) - {i, j}
    S = set(range(24)) - covered
    assert len(covered) == 12 and S == {10, t, *range(14, 24)}
    assert S - {10, t} == set(range(14, 24))
    # These ten vertices induce K3 + K3 + 4K1, regardless of cross deletions.

def profile(load):
    return tuple(sorted(load[:3]) + sorted(load[3:]))

@lru_cache(None)
def steps(p, budget):
    # Multiplicity counts labeled choices, not just distinct profiles.
    out = Counter()
    for deleted in options[budget]:
        if any(p[i] == caps[i] for i in deleted):
            continue
        load = list(p)
        for i in deleted:
            load[i] += 1
        out[profile(load)] += 1
    return tuple(out.items())

# Process 1 and 3 first; h is the number of the six explicit matchings
# that survive. No later row can destroy any of these h matchings.
dp = Counter()
for a, b in product(options[1], repeat=2):
    h = sum(i not in a and j not in b for i, j in permutations(range(3), 2))
    load = [(i in a) + (i in b) for i in range(9)]
    dp[profile(load), h] += 1
assert sum(dp.values()) == 100

# Remaining rows: four triangle vertices (budget 1), five K5 vertices (3).
for budget in (1,) * 4 + (3,) * 5:
    nxt = Counter()
    for (p, h), count in dp.items():
        for q, multiplicity in steps(p, budget):
            nxt[q, h] += count * multiplicity
    dp = nxt

hist = Counter()
for (_, h), count in dp.items():
    hist[h] += count
print("unrestricted labeled degree-admissible masks:", sum(hist.values()))
print("surviving explicit nonextendible six-matchings -> masks:", sorted(hist.items()))
print("masks not rejected by these six witnesses:", hist[0])
```
