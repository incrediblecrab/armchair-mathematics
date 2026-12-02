```python
from collections import Counter, defaultdict
from importlib.util import find_spec
from shutil import which
import networkx as nx

print("tools:", {t: which(t) for t in
      ("geng", "nauty-geng", "genreg", "dreadnaut", "nauty-shortg", "c++", "g++")
      if which(t)})
print("modules:", [m for m in ("pynauty", "igraph", "sage", "numba", "rdkit")
                   if find_spec(m) is not None])

def neighbors(G):
    return [sum(1 << j for j in G[i]) for i in range(len(G))]

def local_degrees(mask, adj):
    return [(a & (mask if mask & (1 << i) else ~mask)).bit_count()
            for i, a in enumerate(adj)]

L = nx.complete_bipartite_graph(3, 3)
L.remove_edge(0, 3)
L.add_edges_from([(0, 6), (6, 3)])
R = nx.disjoint_union(L, L)
R.add_edges_from([(6, 14), (13, 14)])

def cap_profile(G, port):
    adj, counts = neighbors(G), Counter()
    for m in range(1 << len(G)):
        deg = local_degrees(m, adj)
        same = (m >> port) & 1  # external parent is black
        deg[port] += same
        if max(deg) <= 1:
            counts[same, 2*m.bit_count() - len(G)] += 1
    return counts

caps = {k: cap_profile(G, p) for k, G, p in (("L", L, 6), ("R", R, 14))}
print("exact cap multiplicities (same as black parent, weight):", caps)
assert caps["L"] == {(0, -1): 2}
assert caps["R"] == {(0, 1): 4, (1, -1): 4}

def edge_orbits(A):
    edges = {tuple(sorted(e)) for e in A.edges()}
    autos = list(nx.isomorphism.GraphMatcher(A, A).isomorphisms_iter())
    while edges:
        u, v = min(edges)
        orbit = {tuple(sorted((f[u], f[v]))) for f in autos}
        assert orbit <= edges
        edges -= orbit
        yield u, v

def test_edge(A, p, u, v):
    r = len(A)
    H = A.copy()
    H.remove_edge(u, v)
    H.add_edges_from([(u, r), (v, r)])
    adj = neighbors(H)
    found = {"L": 0, "R": 0}
    for m in range(1 << len(H)):
        root_black = (m >> r) & 1
        deg = local_degrees(m, adj)
        deg[r] += root_black
        if max(deg) > 1:
            continue
        d = 2*m.bit_count() - len(H)
        p_spin = 2*((m >> p) & 1) - 1
        for k, states in caps.items():
            for same, w in states:
                if deg[p] + same <= 1 and d + p_spin*w == -1:
                    found[k] |= 1 << root_black
    return found

arms, counts = Counter(), defaultdict(Counter)
for A in nx.graph_atlas_g():
    degrees = dict(A.degree())
    if (list(degrees.values()).count(2) != 1
            or not all(d in (2, 3) for d in degrees.values())
            or not nx.is_connected(A)):
        continue
    n = len(A)
    p = next(i for i in A if degrees[i] == 2)
    arms[n] += 1
    for u, v in edge_orbits(A):
        for k, flag in test_edge(A, p, u, v).items():
            counts[n, k][flag] += 1
            if not flag:
                print("MISSING", n, sorted(A.edges()), p, (u, v), k)

print("atlas census: order, arms, cap, (white only, black only, both, neither)")
for (n, k), c in sorted(counts.items()):
    print(n, arms[n], k, tuple(c[i] for i in (1, 2, 3, 0)))
```
