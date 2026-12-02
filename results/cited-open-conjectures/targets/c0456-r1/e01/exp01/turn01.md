```python
from collections import Counter
from itertools import combinations
import networkx as nx

# The supplied paper cites the 16-vertex witness but does not show its
# adjacency list. Construct a witness independently from two pentagons.
G = nx.Graph()
G.add_nodes_from(range(16))
for start in (0, 5):
    nx.add_cycle(G, range(start, start + 5))
G.add_edge(0, 5)
for w, (u, v) in enumerate([(0, 5), (1, 2), (3, 4), (6, 7), (8, 9)], 10):
    G.add_edges_from([(w, u), (w, v), (15, w)])

planar, emb = nx.check_planarity(G)
assert planar
emb.check_structure()
seen = set()
faces = []
for u in G:
    for v in emb.neighbors_cw_order(u):
        if (u, v) not in seen:
            faces.append(emb.traverse_face(u, v, seen))
print("Oriented face boundaries:", faces)
print("V, E, F, Euler characteristic:", len(G), G.number_of_edges(),
      len(faces), len(G) - G.number_of_edges() + len(faces))

common = Counter(len(set(G[u]) & set(G[v])) for u, v in combinations(G, 2))
print("Common-neighbor histogram over all unordered vertex pairs:", dict(sorted(common.items())))
assert max(common) <= 1

for k in (5, 6):
    tested = count = 0
    first = None
    for s in combinations(range(16), k):
        tested += 1
        if all(not G.has_edge(u, v) for u, v in combinations(s, 2)):
            count += 1
            if first is None:
                first = s
    print(f"k={k}: tested={tested}, independent={count}, first={first}")
    assert count > 0 if k == 5 else (tested, count) == (8008, 0)
```
