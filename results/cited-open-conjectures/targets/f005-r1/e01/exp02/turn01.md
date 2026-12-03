```python
from collections import defaultdict
from itertools import combinations, count
import networkx as nx

def digits(s):
    return frozenset(map(int, s))

def label(f):
    return "".join(map(str, sorted(f)))

seed = tuple(map(digits, "0127 1237 0257 1367 0368 1368 0568 1568 0258 0348 0349 1459 3459 1569".split()))
A, B, ridge = map(digits, ("0127", "3459", "359"))
empty = frozenset()

def dual_edges(facets):
    return {frozenset((f, g)) for f, g in combinations(facets, 2) if len(f & g) == 3}

def build(t, s):
    fresh = count(10)
    m = dict(enumerate(range(10)))
    blocks = []
    for i in range(t):
        if i:
            m = {2: m[3], 0: m[4], 7: m[5], 1: m[9]}
            for v in sorted(set(range(10)) - m.keys()):
                m[v] = next(fresh)
        blocks.append({frozenset(m[v] for v in f) for f in seed})
    exit_facet = frozenset(m[v] for v in B)
    window = [m[v] for v in (3, 5, 9)]
    tail_path = [exit_facet]
    for _ in range(s):
        window.append(next(fresh))
        tail_path.append(frozenset(window))
        window = window[1:]
    return blocks, tail_path

def certify(t, s):
    blocks, tail = build(t, s)
    facets = set(tail).union(*blocks)
    edges = dual_edges(facets)
    G = nx.Graph()
    G.add_nodes_from(facets)
    G.add_edges_from(edges)
    expected_edges = set().union(*(dual_edges(b) for b in blocks))
    expected_edges.update(frozenset(pair) for pair in zip(tail, tail[1:]))

    stars = defaultdict(set)
    for f in facets:
        for k in range(len(f) + 1):
            for face in combinations(f, k):
                stars[frozenset(face)].add(f)

    disconnected, nonflag, vertex_checks = [], [], {}
    for face, containing in stars.items():
        if not nx.is_connected(G.subgraph(containing)):
            disconnected.append(face)
        link_facets = {f - face for f in containing}
        skeleton = nx.Graph()
        for h in link_facets:
            skeleton.add_nodes_from(h)
            skeleton.add_edges_from(combinations(h, 2))
        maximal = {frozenset(c) for c in nx.find_cliques(skeleton)} or {empty}
        if maximal != link_facets:
            nonflag.append(face)
        if len(face) == 1:
            vertex_checks[next(iter(face))] = (len(link_facets), len(maximal ^ link_facets))

    n = len(set().union(*facets))
    connected = empty not in disconnected
    diameter = nx.diameter(G) if connected else None
    distance = nx.shortest_path_length(G, A, tail[-1]) if connected else None
    fd = 1 + max(map(len, nonflag), default=-1)

    if (t, s) == (1, 0):
        print("Seed face counts, sizes 0..4:", [sum(len(f) == k for f in stars) for k in range(5)])
        print("Disconnected stars:", disconnected, "nonflag links indexed by:", nonflag)
        print("Vertex 0..9 (link facets, symmetric difference with maximal cliques):",
              [vertex_checks[v] for v in range(10)])
        triangle = digits("013")
        print("013 absent:", triangle not in stars, "edge carriers:",
              {label(triangle-{v}): min(map(label, stars[triangle-{v}])) for v in sorted(triangle)})
        lengths = nx.single_source_shortest_path_length(G, A)
        print("BFS layers from 0127:", [sorted(label(f) for f in lengths if lengths[f] == k)
                                        for k in range(max(lengths.values()) + 1)])
        for end in (A, B):
            print("Used ridges of", label(end), sorted(label(end & g) for g in G[end]))
        print("Facets containing 359:", sorted(map(label, stars[ridge])))
    if (t, s) == (2, 0):
        print("Shared facets:", sorted(map(label, blocks[0] & blocks[1])),
              "component sizes after deleting seam:", sorted(map(len, nx.connected_components(G.subgraph(facets-{B})))),
              "cross-seam edges bypassing seam:", len(edges - expected_edges))

    ok = (all(len(f) == 4 for f in facets) and not disconnected and fd == 1
          and edges == expected_edges and n == 6*t + 4 + s and distance == diameter == 7*t + s)
    if not ok:
        print("MISMATCH", (t, s), "n, fd, distance, diameter:", (n, fd, distance, diameter),
              "disconnected stars:", disconnected, "nonflag links:", nonflag,
              "edge discrepancies:", edges ^ expected_edges)
    return n, diameter, ok

for t in range(1, 8):
    results = [certify(t, s) for s in range(6)]
    print("t =", t, "s = 0..5: (n, diameter) =", [(n, d) for n, d, _ in results],
          "all certificates match:", all(ok for _, _, ok in results))
```
