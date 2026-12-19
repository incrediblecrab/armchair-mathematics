```python
from collections import Counter
from itertools import combinations
from math import comb
import numpy as np

def masks(n, max_weight):
    return [sum(1 << i for i in c)
            for k in range(max_weight + 1)
            for c in combinations(range(n), k)]

tail = masks(10, 10)  # increasing cardinality, then lexicographic on tuples
H = np.zeros((4, 1025), dtype=np.int64)
for d in (1, 2, 3):
    flips = masks(10, d - 1)
    covered = set()
    H[d, 0] = 1024
    for a, x in enumerate(tail, 1):
        covered.update(x ^ f for f in flips)
        H[d, a] = 1024 - len(covered)

# Independently verify every H entry from the common-omission definition.
T = np.array(tail)
pop = np.array([x.bit_count() for x in range(1024)])
omit = 10 - pop[T[:, None] | T[None, :]]
rank = np.arange(1024)
for d in (1, 2, 3):
    first_bad = np.where(omit < d, rank, 1024).min(axis=1)
    assert np.array_equal(H[d, 1:], np.minimum.accumulate(first_bad))
assert H[3, 260] >= 260 and H[1, 512] >= 512 and H[1, 513] < 513

def katona(m, t):
    free = (m - t) % 2
    return (1 << free) * sum(comb(m - free, j) for j in range((m-t)//2 + 1))

products = {k: katona(k, 2) * katona(16-k, 3) for k in range(2, 14)}
benchmark = max(products.values())
print("product maximum, core split sizes:", benchmark,
      [k for k, v in products.items() if v == benchmark])

edges = (0b000011, 0b000110, 0b000101)
core = masks(6, 2)  # omitted core coordinates
def requirements(C):
    return tuple(3 - (C & E).bit_count() for E in edges)

patterns = Counter(requirements(C) for C in core if C not in edges)
print("ordinary requirement multiplicities:", sorted(patterns.items()))
print("H1,H2,H3 at 260 and 261:", H[1:, 260:262].T.tolist())

b0, c0 = np.tril_indices(252)
b0 += 261
c0 += 261
hist = Counter()
by_a = {}
best, arg = -1, None
for a in range(261, 513):
    ok = (b0 <= a) & (b0 <= H[2, a]) & (c0 <= H[2, a]) & (c0 <= H[2, b0])
    b, c = b0[ok], c0[ok]
    if not b.size:
        continue
    score = a + b + c
    for (i, j, k), multiplicity in patterns.items():
        cap = np.minimum(min(260, H[i, a]), np.minimum(H[j, b], H[k, c]))
        score += multiplicity * cap
    vals, counts = np.unique(score, return_counts=True)
    hist.update(dict(zip(map(int, vals), map(int, counts))))
    z = int(score.argmax())
    by_a[a] = int(score[z])
    if by_a[a] > best:
        best, arg = by_a[a], (a, int(b[z]), int(c[z]))

print("sorted triples before/after compatibility:", comb(254, 3), sum(hist.values()))
print("five highest sizes (size, sorted profiles):",
      [(v, hist[v]) for v in sorted(hist, reverse=True)[:5]])
print("best by largest-edge size:",
      [(a, by_a.get(a)) for a in (261, 262, 270, 300, 350, 400, 450, max(by_a), 512)])
print("best triple, size, deficit:", arg, best, benchmark-best)

# A short independent upper certificate: all 19 ordinary cores miss an
# edge, and 11 of them miss the largest edge.
assert all(3 in r for r in patterns)
assert sum(m for r, m in patterns.items() if r[0] == 3) == 11
upper = {a: int(3*a + 11*H[3, a] + 8*H[3, 261]) for a in range(261, 513)}
print("one-variable upper bound, equality indices:", max(upper.values()),
      [a for a, u in upper.items() if u == best])
assert max(upper.values()) == best

# Rebuild the maximizer and check every core pair, including self-pairs,
# against the actual tail masks rather than the neighborhood table.
sizes = dict(zip(edges, arg))
for C in core:
    if C not in sizes:
        sizes[C] = min(260, *(int(H[d, a]) for d, a in zip(requirements(C), arg)))
meet = pop[T[:, None] & T[None, :]]
min_inter = min_omit = 16
for i, C in enumerate(core):
    for D in core[i:]:
        s, t = sizes[C], sizes[D]
        min_inter = min(min_inter, 6 - (C | D).bit_count() + int(meet[:s, :t].min()))
        min_omit = min(min_omit, (C & D).bit_count() + int(omit[:s, :t].min()))
assert sum(sizes.values()) == best and min_inter >= 2 and min_omit >= 3
print("ordinary sizes:", dict(Counter(sizes[C] for C in core if C not in edges)))
print("actual minimum intersection, maximum union:", min_inter, 16-min_omit)
```
