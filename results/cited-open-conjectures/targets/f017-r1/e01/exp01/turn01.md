```python
from collections import defaultdict
from itertools import combinations
import networkx as nx

# Read a, b, c as vertices 10, 11, 12.
groups = {
    "a": "0127 0257 1237 0258 1367",
    "b": "0258 1367 0568 1368 0368 1568 0348 1569",
    "c": "0348 1569 0349 1459 3459",
}
facets = {t + v: frozenset(t + v)
          for v, group in groups.items() for t in group.split()}
assert len(set(facets.values())) == len(facets) == 18
assert all(len(f) == 5 for f in facets.values())
vertices = sorted(set.union(set(), *facets.values()))
print("Facets:", " ".join(facets))
print("n =", len(vertices), "d = 5")

incident = defaultdict(list)
for name, f in facets.items():
    for k in range(len(f) + 1):
        for s in combinations(f, k):
            incident[frozenset(s)].append(name)
faces = set(incident)
print("Face counts by cardinality 0..5:",
      [sum(len(s) == k for s in faces) for k in range(6)])

dual = nx.Graph()
dual.add_nodes_from(facets)
dual.add_edges_from((x, y) for x, y in combinations(facets, 2)
                    if len(facets[x] & facets[y]) == 4)
bad_stars = {}
for s, names in incident.items():
    components = list(nx.connected_components(dual.subgraph(names)))
    if len(components) != 1:
        bad_stars["".join(sorted(s)) or "empty"] = [sorted(c) for c in components]
print("Normality failures:", len(bad_stars), "of", len(faces), bad_stars)

def link_check(s):
    link = {t - s for t in faces if s <= t}
    graph = nx.Graph()
    graph.add_nodes_from(next(iter(t)) for t in link if len(t) == 1)
    graph.add_edges_from(tuple(t) for t in link if len(t) == 2)
    maximal = ([frozenset(c) for c in nx.find_cliques(graph)]
               if graph else [frozenset()])
    missing = sorted("".join(sorted(c)) for c in maximal if c not in link)
    return len(maximal), missing

checks = {s: link_check(s) for s in faces}
bad_links = [s for s, (_, missing) in checks.items() if missing]
print("Vertex link: vertex, maximal cliques tested, failures, missing cliques")
for v in vertices:
    count, missing = checks[frozenset([v])]
    print(v, count, len(missing), missing)
print("Nonflag links by face cardinality 0..5:",
      [sum(len(s) == k for s in bad_links) for k in range(6)])
fd = 1 + max(map(len, bad_links), default=-1)
print("fd =", fd)

m = frozenset("013")
proper = [frozenset(t) for k in range(len(m)) for t in combinations(sorted(m), k)]
print("013 absent:", m not in faces, "; all proper subsets present:",
      all(t in faces for t in proper))
print("Facets witnessing its edges:",
      {e: incident[frozenset(e)] for e in ("01", "03", "13")})

start, end = "0127a", "3459c"
dist = nx.single_source_shortest_path_length(dual, start)
layers = [sorted(f for f, r in dist.items() if r == i)
          for i in range(max(dist.values()) + 1)]
print("BFS layers from", start, ":", layers)
print("Layer sizes:", list(map(len, layers)))
print("Layer of", end, ":", dist.get(end))
if end in dist:
    print("Shortest path:", " -> ".join(nx.shortest_path(dual, start, end)))
diam = nx.diameter(dual) if nx.is_connected(dual) else None
bound = len(vertices) - 5
print("Dual edges:", dual.number_of_edges(), "diameter:", diam, "Hirsch bound:", bound)
print("Dimension-4 counterexample:",
      not bad_stars and fd == 1 and dist.get(end, -1) > bound)
```
