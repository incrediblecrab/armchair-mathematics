```python
from math import comb
from functools import reduce
from operator import or_
import numpy as np

def T(d, h):
    return sum(comb(d, k) for k in range(h, d + 1))

def M(d, t):
    e = d - (d - t) % 2
    return (1 << (d - e)) * T(e, (e + t) // 2)

products = {m: M(m, 2) * M(29 - m, 2) for m in range(2, 28)}
P = max(products.values())

# Bit 0 denotes coordinate 1. Minimal masks must be incomparable and
# intersect pairwise in at least two bits; their upward closure then works.
def generators(prefix, choices):
    yield prefix
    for i, x in enumerate(choices):
        rest = [y for y in choices[i + 1:]
                if (x & y) not in (x, y) and (x & y).bit_count() >= 2]
        yield from generators(prefix + (x,), rest)

S = range(32)
G = list(generators((), [s for s in S if s.bit_count() >= 2]))
H = np.array([[any((s & x) == x for x in g) for s in S] for g in G],
             dtype=np.int64)
a = 7 + H[:, ::-1] - H
b = a[:, ::-1]
common = np.array([[(s & t).bit_count() for t in S] for s in S])

def minimum(threshold, trace_common):
    return int((trace_common + np.maximum(
        0, threshold[:, None] + threshold[None, :] - 12)).min())

# Each check includes the diagonal. Ones depend only on H, zeros only on J.
ones = [minimum(row, common) for row in a]
zeros = [minimum(row, common[::-1, ::-1]) for row in b]
assert min(ones) >= 2 and min(zeros) >= 2

tails = np.array([T(12, k) for k in range(13)], dtype=np.int64)
sizes = tails[a] @ tails[b].T
best = int(sizes.max())
winners = np.argwhere(sizes == best)
i, j = map(int, winners[0])
support = np.array([reduce(or_, g, 0) for g in G])
overlap = (support[:, None] & support[None, :]) != 0
disjoint_stars = sum(
    len(G[u]) == len(G[v]) == 1
    and G[u][0].bit_count() == G[v][0].bit_count() == 2
    and (G[u][0] & G[v][0]) == 0
    for u, v in winners
)

print("product benchmark:", P, "maximizing splits:", [m for m in products if products[m] == P])
print("trace families:", len(G), "ordered pairs:", sizes.size)
print("maximum:", best, "excess:", best - P, "maximizing ordered pairs:", len(winners))
print("maximizers that are disjoint two-mask stars:", disjoint_stars)
print("witness minimal masks H, J:", G[i], G[j])
print("witness minima over 1024 ordered trace pairs (common ones, common zeros):", ones[i], zeros[j])
print("second distinct size:", int(sizes[sizes < best].max()))
print("best with overlapping supports:", int(sizes[overlap].max()),
      "excess:", int(sizes[overlap].max()) - P)
```
