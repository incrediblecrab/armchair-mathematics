```python
import itertools as it
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

# L: subdivide edge (0,3) of K_{3,3}, with parts 0..2 and 3..5.
cap = nx.complete_bipartite_graph(3, 3)
cap.remove_edge(0, 3)
cap.add_edges_from([(0, 6), (6, 3)])
L = cap, 6

def join(arms):
    g = nx.Graph()
    g.add_node(0)
    for h, p in arms:
        offset = len(g)
        g.add_edges_from((offset + u, offset + v) for u, v in h.edges())
        g.add_edge(0, offset + p)
    assert nx.is_connected(g) and nx.number_of_selfloops(g) == 0
    return g, 0

# R is the 15-vertex sign-reversing arm found by closure.
R = join([L, L])

def enumerate_colorings(g, extra):
    clauses = list(extra)
    for v in g:
        for a, b in it.combinations(g[v], 2):
            t = [a + 1, v + 1, b + 1]
            clauses.extend([t, [-i for i in t]])
    with Solver(bootstrap_with=clauses) as solver:
        for model in solver.enum_models():
            black = {i-1 for i in model if i > 0}
            assert all(len(comp) <= 2 for cls in (black, set(g)-black)
                       for comp in nx.connected_components(g.subgraph(cls)))
            yield black

for name, (g,p) in zip("LR", (L,R)):
    # With a black external parent a black port requires two white neighbors.
    extra = [[-(p+1), -(u+1)] for u in g[p]]
    hist = Counter((int(p in black), 2*len(black)-len(g))
                   for black in enumerate_colorings(g, extra))
    print(name, "counts by (port black, arm D):", sorted(hist.items()))

expected = [{-2}, {-2,0}, {0,2}, {2,4}]
for k in range(4):
    g, hub = join([L]*(3-k) + [R]*k)
    assert all(d == 3 for _,d in g.degree())
    hist = Counter((int(hub in black), 2*len(black)-len(g))
                   for black in enumerate_colorings(g, []))
    pinned = {d:c for (h,d),c in hist.items() if h}
    assert set(pinned) == expected[k]
    assert all(hist[1-h,-d] == c for (h,d),c in hist.items())
    print("R arms:", k, "order:", len(g), "black-hub D:count:", sorted(pinned.items()),
          "unrestricted support:", sorted({d for _,d in hist}))
```
