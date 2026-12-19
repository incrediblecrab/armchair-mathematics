```python
from itertools import combinations
from collections import Counter
import networkx as nx

codes = [
    "Wl?GGS??G?_D_?G?g??_@A??A?GG??A?C?_??A?G?_???_@",
    "WPeAI?@OG??@?@?Ac??O@D??A_?A???_C?G???_G?G???G@",
]

def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def cofacial(G, s):
    H = G.copy()
    H.add_node(-1)
    H.add_edges_from((-1, v) for v in vertices(s))
    return nx.check_planarity(H)[0]

for code in codes:
    G = nx.from_graph6_bytes(code.encode())
    assert len(G) == 24 and nx.check_planarity(G)[0]
    assert not any(nx.triangles(G).values())
    combined = [0]
    ports = sorted(v for v, d in G.degree if d == 2)
    assert all(d in (2, 3) for _, d in G.degree)
    print("CORE", code, "ports", ports, flush=True)
    for C in sorted(nx.connected_components(G), key=lambda C: (len(C), min(C))):
        H = G.subgraph(C)
        k = 3 * len(C) // 8
        edges = [(1 << a) | (1 << b) for a, b in H.edges]
        def sets_of_size(r):
            for S in combinations(sorted(C), r):
                s = sum(1 << v for v in S)
                if all(e & s != e for e in edges):
                    yield s
        assert not next(sets_of_size(k+1), 0)
        M = list(sets_of_size(k))
        assert M
        combined = [a | b for a in combined for b in M]
        P = sorted(C.intersection(ports))
        facial = set()
        for r in range(len(P)+1):
            for T in combinations(P, r):
                t = sum(1 << v for v in T)
                if cofacial(H, t):
                    facial.add(t)
        largest = sorted(t for t in facial if not any(t != u and t & u == t for u in facial))
        print(" component", sorted(C), "alpha", k, "#maximum", len(M),
              "bridges", sorted(nx.bridges(H)), flush=True)
        for t in largest:
            witness = next((s for s in M if not s & t), None)
            print("  maximal cofacial ports", tuple(vertices(t)), "avoiding maximum set",
                  None if witness is None else tuple(vertices(witness)), flush=True)

    for r in (5, 6):
        counts = Counter()
        for T in combinations(ports, r):
            t = sum(1 << v for v in T)
            hits = all(s & t for s in combined)
            counts[cofacial(G, t), hits] += 1
        print(" size", r, "histogram (cofacial, transversal):", sorted(counts.items()),
              "total maximum sets", len(combined), flush=True)
```
