```python
from collections import Counter
from itertools import combinations
import networkx as nx

# Local vertices: a0,a1,a2 = 0,1,2; b0,b1,b2 = 3,4,5; x = 6; hub = 7.
slots = [(i, 3+j) for i in range(3) for j in range(3) if (i, j) != (0, 0)]
slots += [(0, 6), (3, 6)]
patterns = [
    # ordinary colors, strong colors, lobe word, hub-cycle word, color to drop
    ("01", "ABCD",    "011C001DAB", "0101", "A"),
    ("0",  "ABCDEFG", "0A0CDBE0FG", "0A0B", "E"),
]

def edge(u, v):
    return tuple(sorted((u, v)))

for t in (4, 8, 12, 16, 32, 64):
    G = nx.Graph()
    lobes, bridges, cycle = [], [], []
    for r in range(t):
        v = 8*r
        lobes.append([edge(v+i, v+j) for i, j in slots])
        bridges.append(edge(v+6, v+7))
        cycle.append(edge(v+7, 8*((r+1) % t)+7))
        G.add_edges_from(lobes[-1] + [bridges[-1], cycle[-1]])
    assert len(G) == 8*t and G.number_of_edges() == 12*t
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())

    L = nx.relabel_nodes(nx.line_graph(G), lambda e: edge(*e))
    near = {e: nx.single_source_shortest_path_length(L, e, cutoff=2) for e in L}

    # Exhaust all 1024 subsets of one lobe, using distances in the full graph.
    if t == 4:
        H = lobes[0]
        hist = Counter(near[e].get(f, 3) for e, f in combinations(H, 2))
        caps = []
        for s in (1, 2):
            valid = Counter()
            for size in range(len(H)+1):
                for F in combinations(H, size):
                    if all(near[e].get(f, 3) > s for e, f in combinations(F, 2)):
                        valid[size] += 1
            caps.append(max(valid))
            print(f"Lobe: s={s}, valid subsets by size={dict(sorted(valid.items()))}")
        print("Lobe edge-pair distances (3 means >=3):", dict(sorted(hist.items())))
        assert caps == [3, 1]

    results = {}
    for ordinary, strong, word, rim, drop in patterns:
        colors = {}
        for r in range(t):
            colors.update(zip(lobes[r], word, strict=True))
            colors[bridges[r]] = "CD"[r % 2]
            colors[cycle[r]] = rim[r % 4]
        assert colors.keys() == near.keys()
        for deleted in (None, drop):
            F = {e: c for e, c in colors.items() if c != deleted}
            for e, c in F.items():
                assert c in ordinary + strong
                for f, d in near[e].items():
                    if f != e and F.get(f) == c:
                        assert d > (1 if c in ordinary else 2), (t, e, f, c, d)
            j, k = len(ordinary), len(strong) - int(deleted is not None)
            # All lobes are isomorphic; only t bridges and t cycle edges lie outside.
            upper = t * min(10, j*caps[0] + k*caps[1]) + 2*t
            assert len(F) == upper
            results[j, k] = len(F)
    print(f"t={t}, n={len(G)}, m={G.number_of_edges()}, exact C(j,k)={results}")
```
