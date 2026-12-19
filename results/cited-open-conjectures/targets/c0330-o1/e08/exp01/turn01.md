```python
from collections import Counter
from itertools import combinations, product
from math import comb

A, T = range(7), range(7, 18)
matching = ((0, 1), (2, 3), (4, 5))
inside = [0] * 7
for u, v in matching:
    inside[u] |= 1 << v
    inside[v] |= 1 << u

def low_neighborhoods(x):
    return [inside[x] | sum(1 << t for t in S)
            for S in combinations(T, 7 - inside[x].bit_count())]

required = {(u, v) for u, v in combinations(T, 2) if u < 12 or v == u + 1}
defects = [(7, 8), (7, 12), (7, 13), (7, 14), (12, 13), (13, 14), (14, 15)]
assert all(e in required for e in defects)
f_T = comb(11, 2) - (len(required) - 1)
f_cross = 2*7 + 5*9 - 2*len(matching)
print("F edges (inside T, inside A, cross):", (f_T, len(matching), f_cross))
print("Host edges:", comb(18, 2) - f_T - len(matching) - f_cross)
print("Conjectured:", comb(5, 2) + 5*13 + (13 - 13//10))

tested = survivors = 0
for x, y in [(0, 1), (0, 2), (0, 6)]:
    high_edges = [(u, v) for u, v in matching if {u, v}.isdisjoint((x, y))]
    assert high_edges
    for u, v in high_edges:
        # A new copy must use uv. Even its endpoints have repaired F-degree
        # 8, so no high outsider is a center. At most three centers lie in T.
        assert 9 - 1 > 18 - 11
        assert len(T) - (9 - inside[u].bit_count()) == 3
    # Both low outsiders must therefore be centers of this same repair.
    # Their F-neighborhoods do not change; the copy must avoid their union.
    capacity = Counter(18 - (a | b).bit_count()
                       for a, b in product(low_neighborhoods(x), low_neighborhoods(y)))
    passed = sum(count for size, count in capacity.items() if size >= 11)
    print("low pair:", (x, y), "required high-high repairs:", high_edges,
          "neighborhood pairs:", capacity.total(), "max available vertices:", max(capacity),
          "pairs attaining max:", capacity[max(capacity)], "survivors:", passed)
    tested += capacity.total() * len(defects)
    survivors += passed * len(defects)

print("Across 21 symmetry cases, neighborhood pairs:", tested, "survivors:", survivors)
assert survivors == 0
```
