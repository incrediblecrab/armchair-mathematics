```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Glucose4

def edge(u, v):
    return (min(u, v), max(u, v))

def edges(G):
    return sorted(edge(u, v) for u, v in G.edges())

def loupekine(twist):
    # Three Petersen fragments, each made by deleting the outer path 0-1-2
    # from NetworkX's Petersen graph. Surviving vertices 3,...,9 map to 0,...,6.
    G = nx.Graph()
    def vertex(i, a):
        return 7 * (i % 3) + a - 3
    P = nx.petersen_graph().subgraph(range(3, 10))
    for i in range(3):
        G.add_edges_from((vertex(i, a), vertex(i, b)) for a, b in P.edges())
        left = (5, 4) if twist and i == 2 else (4, 5)
        for a, b in zip((3, 7), left):
            G.add_edge(vertex(i, a), vertex(i + 1, b))
        G.add_edge(vertex(i, 6), 21)
    assert len(G) == 22 and all(d == 3 for _, d in G.degree())
    return G

def edge_orbits(G):
    autos = list(GraphMatcher(G, G).isomorphisms_iter())
    unseen = set(edges(G))
    while unseen:
        u, v = min(unseen)
        orbit = {edge(a[u], a[v]) for a in autos}
        assert orbit <= unseen
        unseen -= orbit
        yield (u, v), len(orbit)

def checked(G, coloring):
    # Independent verifier: shortest paths in the actual line graph.
    assert set(coloring) == set(edges(G))
    L = nx.line_graph(G)
    for e in L:
        c = coloring[edge(*e)]
        assert 0 <= c < 6
        for f in nx.single_source_shortest_path_length(L, e, cutoff=1 + (c >= 2)):
            assert f == e or coloring[edge(*f)] != c, (e, f, c)

patterns = ["".join(w) for w in product("OS", repeat=3) if w != ("O", "O", "O")]

def rooted_table(B, uv):
    G = B.copy()
    p, x = len(G), len(G) + 1
    u, v = uv
    G.remove_edge(u, v)
    boundary = [edge(p, x), edge(p, u), edge(p, v)]
    G.add_edges_from(boundary)
    E = edges(G)
    def var(i, c):
        return 6*i + c + 1
    cnf = []
    for i in range(len(E)):
        row = [var(i, c) for c in range(6)]
        cnf.append(row)
        cnf.extend([-a, -b] for a, b in combinations(row, 2))
    for (i, e), (j, f) in combinations(enumerate(E), 2):
        incident = not set(e).isdisjoint(f)
        if incident or any(G.has_edge(a, b) for a in e for b in f):
            for c in range(0 if incident else 2, 6):
                cnf.append([-var(i, c), -var(j, c)])
    models = {}
    with Glucose4(bootstrap_with=cnf) as solver:
        for w in patterns:
            palettes = {"O": iter(range(2)), "S": iter(range(2, 6))}
            colors = [next(palettes[t]) for t in w]
            units = [var(E.index(e), c) for e, c in zip(boundary, colors)]
            if solver.solve(assumptions=units):
                model = set(solver.get_model())
                coloring = {e: next(c for c in range(6) if var(i, c) in model)
                            for i, e in enumerate(E)}
                assert [coloring[e] for e in boundary] == colors
                checked(G, coloring)
                models[w] = coloring
    return G, x, boundary, models

bases = {"K4": nx.complete_graph(4), "K33": nx.complete_bipartite_graph(3, 3),
         "P": nx.petersen_graph(), "L0": loupekine(0), "L1": loupekine(1)}
assert not nx.is_isomorphic(bases["L0"], bases["L1"])
lobes, names = [], []
print("Patterns (bridge, arm to smaller endpoint, arm to larger):", *patterns)
for name, B in bases.items():
    for uv, size in edge_orbits(B):
        lobe = rooted_table(B, uv)
        lobes.append(lobe)
        names.append((name, uv))
        print(name, uv, "orbit size", size, "feasible", ",".join(lobe[3]), flush=True)

def compatible(ws):
    k = sum(w[0] == "S" for w in ws)
    return 3-k <= 2 and all(w[1:].count("S") <= 4-k for w in ws)

def assemble(ids, ws):
    k = sum(w[0] == "S" for w in ws)
    bridge_colors = {"O": iter(range(2)), "S": iter(range(2, 2+k))}
    H, C = nx.Graph(), {}
    for i, (r, w) in enumerate(zip(ids, ws)):
        G, x, bd, models = lobes[r]
        M = models[w]
        perm = {M[bd[0]]: next(bridge_colors[w[0]])}
        for e in bd[1:]:
            c = M[e]
            available = range(2+k, 6) if c >= 2 else range(2)
            perm[c] = next(a for a in available if a not in perm.values())
        for palette in (range(2), range(2, 6)):
            src = [a for a in palette if a not in perm]
            dst = [a for a in palette if a not in perm.values()]
            perm.update(zip(src, dst))
        def label(v):
            return 0 if v == x else 1 + 24*i + v
        for (u, v), c in M.items():
            f = edge(label(u), label(v))
            H.add_edge(*f)
            C[f] = perm[c]
    assert all(d == 3 for _, d in H.degree())
    checked(H, C)
    return H, C

hist, orders, bad = Counter(), Counter(), []
sample = None
for ids in combinations_with_replacement(range(len(lobes)), 3):
    ks, first = set(), None
    for ws in product(*(lobes[r][3] for r in ids)):
        if compatible(ws):
            ks.add(sum(w[0] == "S" for w in ws))
            if first is None:
                first = ws
    hist[tuple(sorted(ks))] += 1
    if first is None:
        bad.append(tuple(names[r] for r in ids))
    else:
        H, C = assemble(ids, first)
        orders[len(H)] += 1
        if all(names[r][0] == "K33" for r in ids):
            sample = (first, "".join(str(C[e]) for e in edges(H)))
print("rooted types:", len(lobes), "triples:", sum(hist.values()))
print("triples by set of feasible strong-bridge counts:", sorted(hist.items()))
print("full-graph verified colorings by vertex count:", sorted(orders.items()))
print("common boundary patterns:", sorted(set.intersection(*(set(l[3]) for l in lobes))))
print("K33 triple example (patterns; colors in lexicographic edge order):", sample)
print("incompatible triples:", bad)
```
