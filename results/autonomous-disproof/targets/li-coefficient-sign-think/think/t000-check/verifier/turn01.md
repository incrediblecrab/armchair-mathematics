```python
from array import array
from collections import Counter
from math import lcm

# Each new vertex has exactly one edge to an earlier vertex, its parent.
parent = array("i", [-1])
depth = array("i", [0])
degree = bytearray([0])
for length in (304929, 304920, 2, 1):
    p = 0
    for _ in range(length):
        v = len(parent)
        parent.append(p)
        depth.append(depth[p] + 1)
        degree.append(1)
        degree[p] += 1
        p = v

n = len(parent)
hubs = [v for v, d in enumerate(degree) if d >= 3]
assert hubs == [0] and degree[0] == 4
leaves = [v for v, d in enumerate(degree) if d == 1]
arms = sorted((depth[v] for v in leaves), reverse=True)
A, B, u, v = arms
print("order, degree histogram, arms, hub leaf neighbors:",
      n, sorted(Counter(degree).items()), arms, sum(parent[w] == 0 for w in leaves))
assert (u, v) == (2, 1) and n % 2 == 1
core = 1 + u + v

# Reserve a largest part M for the hub. If both short arms stay with
# it, a prefix of the remaining parts of sum s fits on one long arm C
# precisely when C+core-M <= s <= C: the complementary sum then fits
# on the other arm. Tile from the leaves; the unfilled vertices form
# the connected hub block.
cutoff = A + core - B - 1
for M in range(cutoff, n + 1):
    lo = B + core - M
    assert M >= core and A + core - M <= B + 1  # the two integer intervals join
    assert n - M >= lo and A >= 0
    assert A - lo + 1 >= M  # steps of size <= M cannot skip the union [lo,A]
print("large-part prefix certificate: all M from", cutoff, "through", n)

# For smaller M, tile B exactly. With D=lcm(1,...,cutoff-1),
# make same-size bundles of mass D; leftover mass of size i is <= D-i.
K = cutoff - 1
D = lcm(*range(1, K + 1))
waste = sum(D - i for i in range(1, K + 1))
assert B % D == 0
reservations = [(M, 0) for M in range(core, K + 1)]
# If M=3, not all parts are 3. Remove a part 1 or 2 as its own short
# arm, leaving the hub and the other short arm in the reserved 3.
assert n % 3 != 0
reservations.extend([(3, 1), (3, 2)])
for M, removed in reservations:
    assert 0 <= M - (core - removed) <= A  # fill the hub block from A
    assert n - M - removed - waste >= B
print("bundle mass, max waste, min bundled mass, required bundles:",
      D, waste, min(n-M-r-waste for M, r in reservations), B // D)
# M=2: odd order forces a 1. Remove a 1 and a 2 as the short arms;
# the remaining tree is a path. M=1 is the singleton partition.
assert n % 2 and (u, v) == (2, 1)

# Proper-coloring sum with three colors of weights 1+t, -1+t, -2t
# in Z[t]/(t^2). F[i] excludes the hub weight, conditional on hub color i.
def mul(x, y):
    return x[0]*y[0], x[0]*y[1] + x[1]*y[0]

weights = ((1, 1), (-1, 1), (0, -2))
F = ((1, 0),) * 3
saved = {}
wanted = set(arms)
for length in range(1, A + 1):
    weighted = [mul(x, f) for x, f in zip(weights, F)]
    a = sum(w[0] for w in weighted)
    b = sum(w[1] for w in weighted)
    F = tuple((a-c, b-d) for c, d in weighted)  # exclude the parent's color
    if length in wanted:
        saved[length] = F

by_hub = []
for i, x in enumerate(weights):
    for length in arms:
        x = mul(x, saved[length][i])
    by_hub.append(x)
k = (n - 3) // 2
# e1=0, e2=-1, e3=2t, higher e's vanish. In odd degree only
# e3*e2^k survives, with multiplier 2*(-1)^k on its t coefficient.
linear = sum(term[1] for term in by_hub)
factor = 2 * (-1)**k
assert sum(term[0] for term in by_hub) == 0 and linear % factor == 0
print("hub contributions (constant, linear):", by_hub)
print("k, linear term, multiplier, e-coefficient:", k, linear, factor, linear // factor)
```
