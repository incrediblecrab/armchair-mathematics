```python
from collections import defaultdict
from functools import cache
from itertools import combinations, product
import numpy as np

N, unit, circ = 32, 33, 165
pairs = list(combinations(range(N), 2))

def ap8_count(blue):
    @cache
    def count(a, b, t, left_first):
        if b - a + 1 < t or (a, b) not in blue:
            return 0
        if t == 2:
            return 1
        if left_first:
            return sum(count(i, b, t - 1, False) for i in range(a + 1, b))
        return sum(count(a, j, t - 1, True) for j in range(a + 1, b))
    return sum(count(a, b, 8, True) for a, b in pairs)

core = {(a, b) for a, b in pairs if min(b - a, N - b + a) <= 4}
common = set(pairs)
stats = defaultdict(list)
profiles = infeasible = 0
worst_four_step = 0

for deficit in product(range(4), repeat=5):
    if sum(deficit) != 3:
        continue
    profiles += 1
    sectors = np.repeat(np.arange(5), [7 - d for d in deficit])

    # Integer coordinates in units of 1/33; index N is an origin fixed at zero.
    lo = np.r_[unit * sectors + 1, 0]
    hi = np.r_[unit * sectors + 32, 0]
    D = hi[None, :] - lo[:, None]  # D[i,j] bounds x[j] - x[i] above.
    np.fill_diagonal(D, 0)
    for i in range(N - 1):
        D[i + 1, i] = min(D[i + 1, i], -1)
    for i in range(N):
        j = (i + 7) % N
        # Otherwise these eight consecutive cyclic points form a blue clique.
        D[j, i] = min(D[j, i], circ * (j < i) - unit - 1)

    for h in range(N + 1):
        D = np.minimum(D, D[:, h, None] + D[None, h, :])
    if (D.diagonal() < 0).any():
        infeasible += 1
        continue

    # Shortest-path potentials give an actual integral placement after pruning.
    x = D[N, :N]
    assert np.all((lo[:N] <= x) & (x <= hi[:N])) and np.all(np.diff(x) > 0)
    assert all(x[(i + 7) % N] + circ * (i + 7 >= N) - x[i] > unit
               for i in range(N))

    blue = {(a, b) for a, b in pairs
            if D[a, b] <= unit or circ + D[b, a] <= unit}
    assert core <= blue
    common &= blue
    worst_four_step = max(worst_four_step, max(
        int(D[i, (i + 4) % N]) + circ * (i + 4 >= N) for i in range(N)))
    stats[tuple(sorted(deficit, reverse=True))].append(ap8_count(blue))

print("profiles:", profiles, "infeasible from unit-arc pruning alone:", infeasible)
for shape, counts in sorted(stats.items()):
    print("deficits:", shape, "profiles:", len(counts),
          "AP8 copies in guaranteed-blue edges (min,max):", (min(counts), max(counts)))
print("maximum clockwise four-step length (units of 1/33):", worst_four_step)
print("common guaranteed edges:", len(common), "equal to C32^4:", common == core)
print("ordered AP8 copies in C32^4:", ap8_count(core))

vertices = (1, 2, 27, 28, 29, 30, 31, 32)
path = tuple(vertices[i] for i in (0, 7, 1, 6, 2, 5, 3, 4))
assert all(tuple(sorted((a - 1, b - 1))) in common for a, b in zip(path, path[1:]))
print("common left-first traversal:", path)
print("cyclic index distances:", [min(abs(a-b), N-abs(a-b)) for a,b in zip(path,path[1:])])
```
