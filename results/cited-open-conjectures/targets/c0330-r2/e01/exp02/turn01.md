```python
from collections import Counter
from itertools import combinations
from math import comb

S, C = range(10), (10, 11, 12, 13)
seed = {e for e in combinations(S, 2) if e[0] < 4}
seed.update([(4, 5), (5, 6), (7, 8), (8, 9)])
cycle = {(10, 11), (11, 12), (12, 13), (10, 13)}
diagonals = [(10, 12), (11, 13)]
sets = list(combinations(S, 4))
cliques = [q for q in sets if all(e in seed for e in combinations(q, 2))]

def longest_path(adj, available):
    def extend(v, remaining):
        return 1 + max((extend(w, remaining - {w})
                        for w in adj[v] & remaining), default=0)
    return max((extend(v, available - {v}) for v in available), default=0)

# After either diagonal, every cycle vertex has degree at most 7.
# A center needs degree 9, so every possible center clique Q is in the seed.
# For fixed Q, a cycle vertex is in its common neighborhood iff its seed
# neighbor set is exactly Q. All other choices for that vertex are equivalent
# for this test: it is absent from the induced common-neighborhood graph.
hist = [Counter() for _ in range(3)]
for q in cliques:
    other = next(a for a in sets if a != q)
    for mask in range(16):
        edges = seed | cycle | {
            (v, c) for i, c in enumerate(C)
            for v in (q if mask & (1 << i) else other)
        }
        assert len(edges) == 54
        for j, diagonal in enumerate([None, *diagonals]):
            adj = [set() for _ in range(14)]
            for u, v in edges | ({diagonal} if diagonal else set()):
                adj[u].add(v)
                adj[v].add(u)
            assert max(len(adj[c]) for c in C) < 9
            common = set.intersection(*(adj[v] for v in q))
            hist[j][longest_path(adj, common)] += 1

# Only the four P3 endpoints have seed degree below six. Each must occur
# in at least one attachment set. Count these assignments by inclusion-exclusion.
min6 = sum((-1)**j * comb(4, j) * comb(10-j, 4)**4 for j in range(5))
print("Labeled assignments:", len(sets)**4, "with minimum degree six:", min6)
print("Seed 4-cliques:", len(cliques), "attachment masks per clique:", 16)
for name, h in zip(["base", "+10--12", "+11--13"], hist):
    print(name, "longest path order -> state count:", sorted(h.items()),
          "states admitting P6:", sum(v for k, v in h.items() if k >= 6))
```
