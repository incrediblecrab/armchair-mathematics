```python
from collections import Counter
from itertools import product
import networkx as nx
import sympy as sp

def edge_products(G):
    return Counter(G.degree[u] * G.degree[v] for u, v in G.edges)

def check(a):
    k = len(a)
    L = 2 + k % 2
    core = nx.path_graph(k + 1)
    prev = []
    for i, t in enumerate(a):
        cur = [(i, j) for j in range(t)]
        core.add_edges_from((u, v) for u in cur for v in [i, i+1] + prev)
        prev = cur

    G = core.copy()
    nx.add_path(G, [k, *range(k+1, k+L), 0])
    H = core.copy()
    nx.add_path(H, ["left", "l", 0])
    nx.add_path(H, [k, "r", "right"])

    # Every old core vertex keeps its degree. Compare signed histograms
    # directly, before evaluating any radicals.
    delta = edge_products(H)
    delta.subtract(edge_products(G))
    delta = {d: c for d, c in delta.items() if c}
    expected = {2: 2} if L == 2 else {2: 2, 4: -1}
    assert delta == expected
    assert nx.shortest_path_length(H, "left", "right") == k + 4
    assert nx.radius(G) == (k + L)//2
    return L, tuple(sorted(delta.items()))

cases = Counter()
for k in range(1, 6):
    for a in product((0, 1, 2, 4), repeat=k):
        cases[check(a)] += 1
for a in [(1, 32, 0, 2, 16, 1), (64, 1, 2, 8, 0, 1, 3)]:
    cases[check(a)] += 1

k = sp.Symbol("k", integer=True, positive=True)
for (L, delta), count in sorted(cases.items()):
    shift = sum(sp.Integer(c)/sp.sqrt(d) for d, c in delta)
    # Compare R(H) minus the Yang-Lu bound at distance k+4
    # with R(G) minus the exact rim radius.
    residual = sp.simplify(shift - ((k+4)/2 + sp.sqrt(2)-1) + (k+L)/2)
    assert residual == 0
    print("L =", L, "cases =", count, "R(H)-R(G) =", shift,
          "leaf distance = k+4; symbolic gap residual =", residual)
```
