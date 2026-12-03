```python
from collections import Counter
from itertools import combinations
import networkx as nx

# Independently audit the best weight-three lift, without the cut-table code.
# IDs 0..3 are X, 4..7 are Y; sheet t adds 8*t.
V = range(16)
rows = ((0,), (2,), (1, 2, 3), (3,))
heavy = [(4+i, v) for i, row in enumerate(rows) for v in row]
omitted = {(0, 2), (1, 3), (6, 4), (6, 5)}
quotient = ({(u, v) for u in range(8) for v in range(8)
             if u != v and u//4 == v//4} - omitted) | {(0, 4), (1, 5)} | set(heavy)
flipped = {(2, 1), (5, 7), (4, 0)}
G = nx.DiGraph()
G.add_nodes_from(V)
for u, v in quotient:
    for t in (0, 1):
        G.add_edge(u + 8*t, v + 8*(t ^ int((u, v) in flipped)))

sets = [s for k in range(3) for s in combinations(V, k)]
surviving = [(s, set(V).difference(s)) for s in sets]
def failed_deletions(H):
    return [s for s, keep in surviving if not nx.is_strongly_connected(H.subgraph(keep))]

assert len(sets) == 137 and len(G.edges) == 56
print("Degree counts (in,out):", dict(Counter((G.in_degree(u), G.out_degree(u)) for u in V)))
print("Failed deletion sets in original:", failed_deletions(G))
fail = {}
for arc in G.edges:
    H = G.copy()
    H.remove_edge(*arc)
    fail[arc] = failed_deletions(H)
print("Critical arcs out of 56:", sum(bool(wits) for wits in fail.values()))
for u, v in heavy:
    h = v + 8*int((u, v) in flipped)
    wits = fail[u, h]
    mate = fail[u ^ 8, h ^ 8]
    assert set(mate) == {tuple(sorted(z ^ 8 for z in s)) for s in wits}
    print("Heavy representative:", (u, h), "failed deletion sets:", wits)

H = G.copy()
H.remove_edge(4, 8)
H.remove_nodes_from((2, 5))
print("Reachable from 4 after deleting 4->8 and vertices 2,5:",
      sorted({4} | nx.descendants(H, 4)))
```
