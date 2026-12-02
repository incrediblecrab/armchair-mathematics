```python
from collections import Counter
from itertools import combinations
import networkx as nx

# Original vertices: 0,1,2,3. Incoming port: 4. Outgoing port: 5.
edges = [(0, 4), (4, 5), (5, 1), (2, 6), (6, 7), (7, 3),
         (0, 2), (0, 3), (1, 2), (1, 3)]
B = nx.Graph(edges)
independent = [frozenset(S) for r in range(9) for S in combinations(range(8), r)
               if not any(u in S and v in S for u, v in edges)]
counts = Counter(map(len, independent))
alpha = max(counts)
triples = [S for S in independent if len(S) == 3]
print("Independent sets by size:", sorted(counts.items()))
print("Maximum set avoiding both ports:",
      sorted(max((S for S in independent if S.isdisjoint({4, 5})), key=len)))

# Find eight equiprobable triples covering every vertex exactly three times.
support = next(F for F in combinations(triples, 8)
               if all(sum(v in S for S in F) == 3 for v in range(8)))
print("Equiprobable triples:", [tuple(sorted(S)) for S in support])
print("Vertex counts out of 8:", [sum(v in S for S in support) for v in range(8)])

# Use the same sampled triple in every block. This local check covers every bridge.
conflicts = sum(5 in S and 4 in S for S in support)
print("Bridge conflicts out of 8:", conflicts)
assert conflicts == 0 and alpha == 3

for k in (1, 2, 3, 8, 32):
    G = nx.Graph()
    G.add_edges_from(((i, u), (i, v)) for i in range(k) for u, v in edges)
    G.add_edges_from(((i, 5), (i + 1, 4)) for i in range(k - 1))
    assert nx.check_planarity(G)[0] and max(dict(G.degree()).values()) == 3
    assert not any(nx.triangles(G).values())
    lifts = [{(i, v) for i in range(k) for v in S} for S in support]
    assert all(not any(u in I and v in I for u, v in G.edges) for I in lifts)
    assert all(sum(v in I for I in lifts) == 3 for v in G)
    lower = max(map(len, lifts))
    upper = k * alpha  # Restriction to each block is independent.
    assert lower == upper
    print(f"k={k}: n={len(G)}, alpha={lower}, slack={8*lower - 3*len(G)}")
```
