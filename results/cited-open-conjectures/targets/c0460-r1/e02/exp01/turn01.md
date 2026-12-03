```python
from collections import Counter
import networkx as nx
import sympy as sp

# Complete bipartite core with one private leaf on each vertex of the larger side.
# The private leaves force their neighbors into every connected dominating set.
rows = []
for t in (3, 4, 5):
    a = t*t - 1
    k = a*a
    G = nx.complete_bipartite_graph(a, k)
    supports = set(range(a, a+k))
    G.add_edges_from((v, v+k) for v in supports)
    n = len(G)

    forced = set(nx.articulation_points(G))
    assert forced == supports and not nx.is_connected(G.subgraph(forced))
    cds = forced | {0}
    assert nx.is_connected(G.subgraph(cds)) and nx.is_dominating_set(G, cds)
    # Every cut vertex is forced, and the forced set alone is disconnected.
    # This witness therefore attains the exact minimum CDS size.
    L = n - len(cds)

    pairs = Counter(tuple(sorted((G.degree[u], G.degree[v]))) for u, v in G.edges)
    R = sp.simplify(sum(c / sp.sqrt(i*j) for (i, j), c in pairs.items()))
    H = n - 2*R
    ecc = Counter(nx.eccentricity(G).values())
    rad = min(ecc)
    rows.append((H-L, t, a, k, n, dict(sorted(pairs.items())), R, H, L,
                 dict(sorted(ecc.items())), R-rad+1))

print("Ranked by H-L: (H-L, t, hubs, supports, n, degree pairs, R, H, L, eccentricities, R-rad+1)")
for row in sorted(rows, reverse=True):
    print(row)
```
