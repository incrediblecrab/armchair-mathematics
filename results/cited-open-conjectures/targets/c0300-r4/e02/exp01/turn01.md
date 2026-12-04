```python
from itertools import combinations
from collections import Counter
import networkx as nx
import shutil
import importlib.util

def independent_masks(G):
    sets = [0]
    for v in sorted(G):
        neighbors = sum(1 << u for u in G[v])
        sets += [s | (1 << v) for s in sets if not (s & neighbors)]
    return sets

def pair_test(G, maxima):
    together = [0] * len(G)
    for s in maxima:
        for v in G:
            if s & (1 << v):
                together[v] |= s
    bad = [(u, v) for u, v in combinations(G, 2)
           if not G.has_edge(u, v) and not (together[u] & (1 << v))]
    triples = [t for t in combinations(G, 3)
               if all(not (together[u] & (1 << v)) for u, v in combinations(t, 2))]
    return bad, triples

# Every eight-vertex core deletes to a graph in the seven-vertex atlas.
cores = []
for H in nx.graph_atlas_g():
    if len(H) != 7 or max(dict(H.degree()).values()) > 3 or any(nx.triangles(H).values()):
        continue
    ports = [u for u in H if H.degree(u) < 3]
    for d in range(4):
        for N in combinations(ports, d):
            if any(H.has_edge(u, v) for u, v in combinations(N, 2)):
                continue
            G = H.copy()
            G.add_node(7)
            G.add_edges_from((7, v) for v in N)
            if min(dict(G.degree()).values()) < 2:
                # Taking a degree-0/1 vertex and applying HT to the remainder gives alpha >= 4.
                continue
            sets = independent_masks(G)
            if max(s.bit_count() for s in sets) != 3 or not nx.check_planarity(G)[0]:
                continue
            if not any(nx.is_isomorphic(G, K) for K in cores):
                cores.append(G)

for G in cores:
    maxima = [s for s in independent_masks(G) if s.bit_count() == 3]
    bad, triples = pair_test(G, maxima)
    print("core8", nx.to_graph6_bytes(G, nodes=range(8), header=False).decode().strip(),
          "edges", sorted(tuple(sorted(e)) for e in G.edges()),
          "ports", sorted(v for v in G if G.degree(v) == 2),
          "maximum_sets", len(maxima), "bad_nonedges", bad, "triples", triples)

# Independently enumerate the two marked claws over the empty core.
cross = [(i, j) for i in (1, 2, 3) for j in (5, 6, 7)]
hist = Counter()
for m in range(1 << len(cross)):
    G = nx.Graph([(0, i) for i in (1, 2, 3)] + [(4, j) for j in (5, 6, 7)])
    G.add_edges_from(e for h, e in enumerate(cross) if m & (1 << h))
    if max(dict(G.degree()).values()) <= 3 and nx.check_planarity(G)[0]:
        hist[max(s.bit_count() for s in independent_masks(G))] += 1
print("empty-core planar labeled completions by alpha:", dict(sorted(hist.items())))
print("local generators:", {x: shutil.which(x) for x in
      ("geng", "nauty-geng", "plantri", "shortg", "nauty-shortg")})
print("optional graph libraries:", {x: importlib.util.find_spec(x) is not None
      for x in ("pynauty", "igraph", "rustworkx")})
```
