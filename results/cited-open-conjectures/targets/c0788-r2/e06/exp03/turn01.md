```python
from itertools import combinations, product
from collections import Counter
import numpy as np

def sites(r):
    return [(r[0] + 4*a, r[1] + 4*b) for a, b in product(range(2), repeat=2)]

# D[t,p,x,y] counts occupancy vectors, not choices of lifted points.
# p is the number of partially occupied sites, capped at two.
def extend(D, q):
    E = D.copy()  # k = 0
    for k in (1, 2, 3):
        R = np.roll(D[:-k], (k*q[0], k*q[1]), axis=(2, 3))
        if k == 3:
            E[k:] += R
        else:
            E[k:, 1] += R[:, 0]
            E[k:, 2] += R[:, 1] + R[:, 2]
    return E

def add_sites(D, Q):
    for q in Q:
        D = extend(D, q)
    return D

base = ((0, 0), (1, 0), (0, 1))
fourths = [v for v in product(range(4), repeat=2) if v not in base]
D0 = np.zeros((17, 3, 8, 8), dtype=np.int64)
D0[0, 0, 0, 0] = 1
core_counts, support_counts = Counter(), Counter()
survivors = []
expected = [1]
for _ in range(11):
    expected = [sum(expected[t-k] for k in range(4) if 0 <= t-k < len(expected))
                for t in range(len(expected) + 3)]

for A, B, C in product(*(combinations(sites(r), 3) for r in base)):
    core = A + B + C
    D = add_sites(D0, core)
    core_counts[int(D[16, 2, 0, 0])] += 1
    for v in fourths:
        for F in combinations(sites(v), 2):
            E = add_sites(D, F)
            assert int(E[16].sum()) == expected[16]
            w = int(E[16, 2, 0, 0])
            support_counts[w] += 1
            if not w:
                survivors.append(core + F)

# Check the lifting step for every pair of missing labels, both partial
# occupancies, and every required high-bit sum. XOR encodes F_2^2 addition.
partials = []
for m in range(4):
    a = [u for u in range(4) if u != m]
    partials.extend([a, [u ^ v for u, v in combinations(a, 2)]])
min_lifts = min(sum((u ^ v) == t for u in a for v in b)
                for a, b, t in product(partials, partials, range(4)))

assert sum(core_counts.values()) == 64
assert sum(support_counts.values()) == 4992
print("nine-site cores: forcing occupancy count -> number of cores:", sorted(core_counts.items()))
print("supports tested:", sum(support_counts.values()))
print("two-partial survivors:", len(survivors))
print("min/max forcing occupancy vectors per support:", min(support_counts), max(support_counts))
print("minimum representations of any required high-bit sum by two partial fibres:", min_lifts)
print("certified lower bound on 16-point zero sums per labeled set:", min_lifts * min(support_counts))
if survivors:
    print("first surviving support:", survivors[0])
else:
    print("binary systems reached: 0; consistent systems: 0")
```
