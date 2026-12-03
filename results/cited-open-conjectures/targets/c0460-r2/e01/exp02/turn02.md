```python
from collections import Counter
from math import isqrt
import networkx as nx
import sympy as sp

Q = 21 * 10**9

def edge_products(G):
    return Counter(G.degree[u] * G.degree[v] for u, v in G.edges)

def s_bounds(G):
    # Integer endpoints enclosing Q*S, from S=n-2R.
    lo = hi = len(G) * Q
    for p, count in edge_products(G).items():
        a = isqrt(Q*Q // p)
        b = a + int(a*a*p != Q*Q)
        lo -= 2 * count * b
        hi -= 2 * count * a
    return lo, hi

def experiment(H, lengths, extras, pad):
    edges = sorted(tuple(sorted(e)) for e in H.edges)
    core = nx.Graph()
    core.add_weighted_edges_from((u, v, int(lengths(u, v) > 1)) for u, v in edges)
    # Minimize retained subdivided links, hence maximize protected leaves.
    tree = nx.minimum_spanning_tree(core)
    G, T = nx.Graph(), nx.Graph()
    G.add_nodes_from(H)
    T.add_nodes_from(H)
    protected = set()

    def attach(u, v, L, omit):
        if L >= 2:
            L += pad
        path = [u, *range(len(G), len(G) + L - 1), v]
        nx.add_path(G, path)
        nx.add_path(T, path[:-1] if omit else path)
        if omit and L >= 2:
            protected.add(path[-2])

    def audit():
        assert G.nodes == T.nodes and nx.is_tree(T)
        assert all(T.degree[v] == 1 for v in protected)
        lo, hi = s_bounds(G)
        assert hi <= Q * len(protected)
        return lo, hi

    for u, v in edges:
        attach(u, v, lengths(u, v), not tree.has_edge(u, v))
    lo, hi = audit()
    steps = 0
    for i, (u, v) in enumerate(edges):
        for L in extras(i, u, v):
            assert L >= 2
            old_lo, old_count = lo, len(protected)
            attach(u, v, L, True)
            lo, hi = audit()
            assert len(protected) == old_count + 1 and hi - old_lo < Q
            steps += 1

    R = sum(c / sp.sqrt(p) for p, c in edge_products(G).items())
    S = sp.expand(len(G) - 2*R)
    return S, (len(G), steps, len(protected), sum(d == 1 for _, d in T.degree),
               -(-hi // Q))

cases = [
    ("bundled cycle", nx.cycle_graph(9),
     lambda u,v: 1+(u+v)%4, lambda i,u,v: [2+j%3 for j in range(1+i%4)]),
    ("book necklace", nx.cycle_graph(8),
     lambda u,v: 1, lambda i,u,v: [2]*(2+i%3)),
    ("two-class K8", nx.complete_graph(8),
     lambda u,v: 7 if u//4 != v//4 else 1, lambda i,u,v: []),
    ("bundled K4", nx.complete_graph(4),
     lambda u,v: 2 if (u,v) in {(0,1),(2,3)} else 1,
     lambda i,u,v: [2]*15 if (u,v) == (0,1) else []),
    ("bundled circular ladder", nx.circular_ladder_graph(7),
     lambda u,v: 3 if u//7 == v//7 else 1,
     lambda i,u,v: [2,4,3] if u//7 != v//7 else [3]*(i%2)),
]

for name, H, lengths, extras in cases:
    S, data = experiment(H, lengths, extras, 0)
    padded_S, padded = experiment(H, lengths, extras, 5)
    assert sp.simplify(S - padded_S) == 0 and data[1:4] == padded[1:4]
    print(f"{name}: n={data[0]} (padded {padded[0]}), additions={data[1]}, "
          f"protected={data[2]}, actual leaves={data[3]}, certified S<={data[4]}")
    if name in {"two-class K8", "bundled K4"}:
        print("  exact S =", S, "; exact unpadded R =", sp.expand((data[0]-S)/2))
```
