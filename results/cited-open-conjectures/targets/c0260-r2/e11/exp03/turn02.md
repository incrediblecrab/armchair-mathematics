```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

codes = """QgAQpY?A@?a??H?G?A??Q?@W?Ao
QgAQpY?A??c@?H?G?A??QC?W?Ao
SgAQpW??C?`??H?G?A??Q?@W?Ap@??__C
SgAQpW????o@?H?G?A??QA?W?Ap@??__C
SgAQpY??@?a??@?G?A??Q?@W?AoO_?@CC
SgAQpY??@?_@?@?G?A?_A?@W?AoO_?@CC
SgAQpY????c@C??G?A??Q?@W?AoO_?@CC
SsO__[G@?C?F?G?C?@??FO?_O@@?@???[
UgAQpW?_?O?@?@?G?A??Q?@W?Ap@??_?C?a??C?W
UgAQpW??C?`??@?G?A??Q?@W?Ap@??_?C?a??C?W
UgAQpW??C?_@?@?G?A?OA?@W?Ap@??_?C?a??C?W
UgAQpW????o@A??G?A??Q?@W?Ap@??_?C?a??C?W
UgAQpW????_@_??G?A??Q?@W?Ap@??__CG_??@_G
UgAQpW????_@_??G?A??Q?@W?Ap@??__C?a?A@?G
UgAQpW??C?`??@?G?A??Q?@W?Ap@???_C?a?C??W
UgAQpW????o@A??G?A??Q?@W?Ap@???_C?a?C??W
UgAQpW????o@?@?G?A??QA?W?Ap@???_C?a?C??W
UgAQpW????_??H?G?A??Q?@W?As@??O_C_G?C@?G
UgAQpW????o??G?G?A??Q?@W?Ap@??__CGG??@_G
UgAQpW????_??G?G?A??Q?@W?As@??O_C_K?C@_?
UgAQpW????_@?H?G?A??Q??W?As@??O_C_C?C?AG
UgAQpW????_@?@_??A??O?@W?Ap@_?`C??`?A?CG
UgAQpY??@????@?G?A??Q?@W?AoO_?@CCOO??B?G
UgAQpY??@????@?G?A??Q?@W?AoO_?@CC?W?C@?G
UgAQpY???????@?G?A??Q?@W?AoO_?@CC_W?CB??
UgAQpY??@????@?G?A??Q?@W?Ao@_?OCC?W?C@?G
UqGX_E?@?@?B?G?C_Go?O??P??O??W??_G?H?O?o
UqGX_E?@?@?B?G?C_Go?O??OG?O??W??`??H?O?o""".split()

def edge(u, v):
    return (min(u, v), max(u, v))

def edgelist(G):
    return sorted(edge(u, v) for u, v in G.edges())

def edge_orbits(G):
    A = nx.to_numpy_array(G, nodelist=range(len(G)), dtype=np.int64)
    B = A.copy()
    labels = [[] for _ in G]
    for _ in range(2, 11):
        B = B @ A
        for L, x in zip(labels, B.diagonal()):
            L.append(int(x))
    nx.set_node_attributes(G, dict(enumerate(map(tuple, labels))), "walks")
    gm = nx.algorithms.isomorphism.GraphMatcher(
        G, G, node_match=lambda x, y: x["walks"] == y["walks"])
    autos = list(gm.isomorphisms_iter())
    left = set(edgelist(G))
    while left:
        u, v = min(left)
        orb = {edge(f[u], f[v]) for f in autos}
        assert orb <= left
        left -= orb
        yield (u, v), len(orb)

def distance_check(G, colors, exact=False):
    assert set(colors) == set(edgelist(G))
    assert all(0 <= c < 6 for c in colors.values())
    mins = [float("inf")] * 6
    L = nx.line_graph(G)
    for a, D in nx.all_pairs_shortest_path_length(L, cutoff=None if exact else 2):
        e = edge(*a)
        c = colors[e]
        for b, d in D.items():
            f = edge(*b)
            if e < f and colors[f] == c:
                mins[c] = min(mins[c], d)
                assert d >= (2 if c < 2 else 3), (e, f, c, d)
    return mins

def signatures(G, root):
    n = len(G)
    H = G.copy()
    H.remove_edge(*root)
    H.add_edges_from([(root[0], n), (root[1], n), (n, n+1)])
    E = edgelist(H)
    stub = E.index((n, n+1))
    rim = [i for i, e in enumerate(E) if n in e and i != stub]
    assert len(rim) == 2

    def v(i, c):
        return 6*i+c+1

    F = []
    for i, e in enumerate(E):
        F.append([v(i, c) for c in range(6)])
        F.extend([-v(i, c), -v(i, d)] for c, d in combinations(range(6), 2))
        for j, f in enumerate(E[:i]):
            if set(e) & set(f):
                forbidden = range(6)
            elif any(H.has_edge(a, b) for a in e for b in f):
                forbidden = range(2, 6)
            else:
                continue
            F.extend([-v(i, c), -v(j, c)] for c in forbidden)

    clean = 6*len(E)+1
    F.append([-clean] + [v(i, c) for i in rim for c in (0, 1)])
    words = {}
    with Minisat22(bootstrap_with=F) as solver:
        for name, color in (("A", 0), ("S", 2), ("C", 2)):
            if not solver.solve(assumptions=[v(stub, color), clean if name == "C" else -clean]):
                continue
            model = set(solver.get_model())
            W = [next(c for c in range(6) if v(i, c) in model) for i in range(len(E))]
            assert W[stub] == color
            assert name != "C" or sum(W[i] >= 2 for i in rim) <= 1
            distance_check(H, dict(zip(E, W)))
            words[name] = W
    return E, stub, rim, words

palettes = [a+b for a in permutations(range(2)) for b in permutations(range(2, 6))]

def glue(n, E, stub, rim, words, hub_colors, exact):
    full = {}
    used = []
    for k, color in enumerate(hub_colors):
        name = "C" if hub_colors == (2, 3, 4) else ("A" if color < 2 else "S")
        W = words[name]
        bad = {c for c in hub_colors if c >= 2 and c != color}
        p = next(p for p in palettes if p[W[stub]] == color
                 and all(p[W[i]] not in bad for i in rim))
        used.append("".join(map(str, p)))
        def vertex(v):
            return 3*(n+1) if v == n+1 else k*(n+1)+v
        for (u, v), c in zip(E, W):
            full[edge(vertex(u), vertex(v))] = p[c]
    T = nx.Graph()
    T.add_edges_from(full)
    assert len(T) == 3*n+4 and all(d == 3 for _, d in T.degree())
    return used, distance_check(T, full, exact)

orbit_counts = defaultdict(Counter)
root_counts = defaultdict(Counter)
full_checks = defaultdict(Counter)
for i, code in enumerate(codes):
    G = nx.from_graph6_bytes(code.encode())
    n = len(G)
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    orbs = list(edge_orbits(G))
    assert sum(m for _, m in orbs) == 3*n//2
    for j, (root, m) in enumerate(orbs):
        E, stub, rim, W = signatures(G, root)
        sig = "".join(k if k in W else "-" for k in "ASC")
        orbit_counts[n][sig] += 1
        root_counts[n][sig] += m
        modes = []
        if "C" in W:
            modes.append((2, 3, 4))
        if "A" in W and "S" in W:
            modes.append((0, 1, 2))
        if not modes:
            print("REJECTED: needs unrestricted full-triple proof", repr(code), root, sig, flush=True)
        exemplar = i == 8 and j == 0
        if exemplar:
            print("Example base graph6, root, orbit size:", repr(code), root, m)
            print("Lobe edge order:", E)
            print("Lobe words:", {k: "".join(map(str, w)) for k, w in W.items()})
        for mode in modes:
            perms, mins = glue(n, E, stub, rim, W, mode, exemplar)
            full_checks[n][mode] += 1
            if exemplar:
                print("Hub colors, lobe palette images of 012345, full distance minima:",
                      mode, perms, mins)
    print("base", i+1, "order", n, "edge orbits", len(orbs), flush=True)

for n in sorted(orbit_counts):
    print("order", n, "orbit signatures", dict(orbit_counts[n]),
          "edge-weighted signatures", dict(root_counts[n]),
          "full triples distance-checked by hub pattern", dict(full_checks[n]))
```
