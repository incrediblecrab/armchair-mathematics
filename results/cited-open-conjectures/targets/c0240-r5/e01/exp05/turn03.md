```python
from collections import Counter
from itertools import combinations
from math import gcd
import networkx as nx

examples = {
    2: (0, 1, 3),
    3: (0, 1, 3, 9),
    4: (0, 1, 4, 14, 16),
    5: (0, 1, 3, 8, 12, 18),
}

# Every perfect difference set has a unique ordered pair with difference 1,
# so a translate contains 0 and 1. Check all such normalized sets.
for q, B in examples.items():
    n = q*q + q + 1
    normalized = set()
    for tail in combinations(range(2, n), q-1):
        D = (0, 1, *tail)
        if len({(a-b) % n for a in D for b in D if a != b}) == n-1:
            normalized.add(D)
    orbit = set()
    for u in range(1, n):
        if gcd(u, n) != 1:
            continue
        for b in B:
            D = tuple(sorted(u*(a-b) % n for a in B))
            if 1 in D:
                orbit.add(D)
    assert normalized == orbit
    print("q, normalized perfect difference sets, affine classes:",
          q, len(normalized), 1)

# Close the order-2 case directly using exact integer signature weights.
B = examples[2]
n = 7
lines = [sum(1 << ((i+b) % n) for b in B) for i in range(n)]
w = Counter(sum(1 << i for i, L in enumerate(lines) if S & L == L)
            for S in range(1 << n))
for minimum in (1, 2):
    G = nx.Graph()
    G.add_nodes_from((t, {"weight": v}) for t, v in w.items()
                     if t.bit_count() >= minimum)
    G.add_edges_from((a, b) for a, b in combinations(list(G), 2) if a & b)
    C, value = nx.algorithms.clique.max_weight_clique(G, weight="weight")
    assert all(a & b for a, b in combinations(C, 2))
    assert value == sum(w[t] for t in C)
    print("q=2, minimum signature size allowed, exact maximum:", minimum, value)
    if value > 16:
        print("counterexample: include all point masks with exact signature in", sorted(C))
```
