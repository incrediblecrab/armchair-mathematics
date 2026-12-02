```python
from itertools import combinations
import networkx as nx

# Each word colors, in order, the b,c,d spokes and the b,c,d forward links.
# A,B are ordinary; X,Y,Z,W are induced. A zero-blank word attains the
# absolute lower bound on the proposed twisted transfer minimum.
P, Q, S, R = "XYZAAB", "YZXBBA", "YZWBBA", "ZYXWAB"

print("t  edges  D(2,4)  same-color pairs checked  min distance (ordinary,induced)")
for t in range(5, 18, 2):
    words = [P, Q] * ((t - 3) // 2) + [P, S, R]
    G = nx.Graph()
    colors = {}
    for i, word in enumerate(words):
        j = (i + 1) % t
        targets = "bcd" if j != 0 else "bdc"
        edges = [((i, "a"), (i, r)) for r in "bcd"]
        edges += [((i, r), (j, s)) for r, s in zip("bcd", targets)]
        for (u, v), color in zip(edges, word, strict=True):
            e = tuple(sorted((u, v)))
            assert u != v and e not in colors
            G.add_edge(*e)
            colors[e] = color

    assert len(G) == 4*t and len(colors) == 6*t
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    L = nx.relabel_nodes(nx.line_graph(G), lambda e: tuple(sorted(e)))
    assert set(L) == set(colors)
    dist = dict(nx.all_pairs_shortest_path_length(L))
    minima = [float("inf"), float("inf")]
    checked = 0
    for e, f in combinations(colors, 2):
        if colors[e] != colors[f]:
            continue
        induced = colors[e] in "XYZW"
        d = dist[e][f]
        assert d >= 2 + induced, (t, e, f, colors[e], d)
        minima[induced] = min(minima[induced], d)
        checked += 1
    print(t, len(colors), 0, checked, tuple(minima))
```
