```python
from collections import defaultdict
from itertools import combinations
import networkx as nx

names = "0127 1237 0257 1367 0368 1368 0568 1568 0258 0348 0349 1459 3459 1569".split()
seed = [tuple(map(int, s)) for s in names]
a, b = names.index("0127"), names.index("3459")
m = len(seed)

def chain(t):
    labels = dict(enumerate(range(10)))
    fresh = 10
    facets = []
    for i in range(t):
        if i:
            labels = {v: labels[w] for v, w in zip((0, 1, 7), (3, 5, 9))}
            for v in range(10):
                if v not in labels:
                    labels[v] = fresh
                    fresh += 1
        facets.extend(frozenset(labels[v] for v in f) for f in seed)
    return facets

def verify(t):
    facets = chain(t)
    assert len(set(facets)) == len(facets) and all(len(f) == 4 for f in facets)
    stars = defaultdict(set)
    for i, f in enumerate(facets):
        for k in range(5):
            for s in combinations(f, k):
                stars[frozenset(s)].add(i)

    dual = nx.Graph()
    dual.add_nodes_from(range(len(facets)))
    dual.add_edges_from((i, j) for i, j in combinations(dual, 2)
                        if len(facets[i] & facets[j]) == 3)

    count, connected, nonflag = [0]*5, [0]*5, [0]*5
    vertex_data = {}
    for s, incident in stars.items():
        k = len(s)
        count[k] += 1
        connected[k] += nx.is_connected(dual.subgraph(incident))

        # In a pure complex the distinct residual facets are exactly the link facets.
        residual = {facets[i] - s for i in incident}
        graph = nx.Graph()
        for r in residual:
            graph.add_nodes_from(r)
            graph.add_edges_from(combinations(r, 2))
        maximal = ({frozenset(c) for c in nx.find_cliques(graph)}
                   if len(graph) else {frozenset()})
        nonflag[k] += maximal != residual
        if t == 1 and k == 1:
            sizes = [len(c) for c in nx.enumerate_all_cliques(graph)]
            vertex_data[next(iter(s))] = (sizes.count(3), len(incident), sizes.count(4))

    dist = nx.single_source_shortest_path_length(dual, a)
    D = nx.diameter(dual)
    bridges = {tuple(sorted(e)) for e in nx.bridges(dual)}
    seams = {(i*m+b, (i+1)*m+a) for i in range(t-1)}
    missing = frozenset((0, 1, 3))
    missing_triangle = missing not in stars and all(missing-{v} in stars for v in missing)
    print(f"t={t} n={count[1]} D={D} endpoint_distance={dist[(t-1)*m+b]} "
          f"excess={D-(count[1]-4)} max_degree={max(dict(dual.degree()).values())} "
          f"bridges={len(bridges)} bridges_exactly_seams={bridges == seams}")
    print("  faces:", count, "connected stars:", connected,
          "nonflag links:", nonflag, "013 minimal nonface:", missing_triangle)
    if t == 1:
        print("  vertex links (3-cliques, triangles, 4-cliques) in vertex order:",
              [vertex_data[v] for v in range(10)])
        print("  BFS layers from 0127:",
              [sorted(names[i] for i in dist if dist[i] == h) for h in range(D+1)])
        for ridge in ("017", "359"):
            print("  incident to", ridge, sorted(names[i] for i in stars[frozenset(map(int, ridge))]))
        print("  degrees of seam facets 0127, 3459:", dual.degree[a], dual.degree[b])

for t in (1, 2, 3, 4, 8, 16):
    verify(t)
```
