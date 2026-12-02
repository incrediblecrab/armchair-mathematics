```python
from collections import Counter
from itertools import combinations
from math import comb
import networkx as nx

# Two pentagons joined by a bridge. Put a triangle on each matching
# edge, then join the five new triangle tips to vertex 15.
pentagons = [(0, 1, 2, 3, 4), (5, 6, 7, 8, 9)]
matching = [(0, 1), (2, 3), (5, 6), (7, 8), (4, 9)]
H = nx.Graph()
for cycle in pentagons:
    nx.add_cycle(H, cycle)
for tip, (u, v) in enumerate(matching, start=10):
    H.add_edges_from([(u, v), (u, tip), (v, tip), (tip, 15)])

V = sorted(H)
edges = sorted(tuple(sorted(e)) for e in H.edges())
assert V == list(range(16))
print("Explicit edges:", edges)

planar, embedding = nx.check_planarity(H)
assert planar and nx.is_connected(H)
embedding.check_structure()
seen, faces = set(), []
for u in V:
    for v in embedding.neighbors_cw_order(u):
        if (u, v) not in seen:
            faces.append(embedding.traverse_face(u, v, seen))
assert len(seen) == 2 * len(edges)
assert len(V) - len(edges) + len(faces) == 2
print("Oriented facial boundaries:", faces)
print("Euler (vertices, edges, faces):", (len(V), len(edges), len(faces)))

N = {v: set(H[v]) for v in V}
common = Counter(len(N[u] & N[v]) for u, v in combinations(V, 2))
assert sum(common.values()) == comb(16, 2) and max(common) <= 1
print("Common-neighbor histogram across all pairs:", dict(sorted(common.items())))

def edge_count(S):
    return sum(v in N[u] for u, v in combinations(S, 2))

witness = (10, 11, 12, 13, 14)
assert edge_count(witness) == 0
six = Counter(edge_count(S) for S in combinations(V, 6))
assert sum(six.values()) == comb(16, 6) == 8008 and six[0] == 0
print("Independent 5-set:", witness)
print("Induced edge-count histogram across all 8008 six-sets:", dict(sorted(six.items())))
print("alpha(H) = 5; 16*alpha(H) = 5*|V(H)| =", 16 * len(witness))
```
