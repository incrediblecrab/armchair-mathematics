```python
from itertools import combinations
from string import ascii_uppercase
import networkx as nx

def subsets(vertices):
    for k in range(len(vertices) + 1):
        for s in combinations(sorted(vertices), k):
            yield frozenset(s)

def digits(s):
    return "".join(sorted(s)) or "empty"

raw = "0127 0257 1237 0258 1367 0568 1368 0368 1568 0348 1569 1459 3459".split()
facets = dict(zip(ascii_uppercase, map(frozenset, raw)))
faces = {s for f in facets.values() for s in subsets(f)}
maximal = {s for s in faces if not any(s < t for t in faces)}
assert len(maximal) == len(raw) and maximal == set(facets.values())
V = frozenset().union(*maximal)
ranks = {len(f) for f in maximal}
print("vertices:", digits(V), "facet sizes:", sorted(ranks))
d, = ranks

G = nx.Graph()
G.add_nodes_from(facets)
G.add_edges_from((a, b) for a, b in combinations(facets, 2)
                 if len(facets[a] & facets[b]) == d - 1)
print("dual edges:", " ".join(a + b for a, b in sorted(G.edges())))
dist = dict(nx.all_pairs_shortest_path_length(G))
print("layers from first facet:", [
    "".join(sorted(b for b, j in dist["A"].items() if j == i))
    for i in range(1 + max(dist["A"].values()))
])
print("diameter:", nx.diameter(G) if nx.is_connected(G) else "disconnected",
      "Hirsch bound:", len(V) - d)

counts = [0] * (d + 1)
bad_stars = {}
bad_links = {}
for s in sorted(faces, key=lambda x: (len(x), digits(x))):
    counts[len(s)] += 1
    star = G.subgraph([a for a, f in facets.items() if s <= f])
    components = sorted("".join(sorted(c)) for c in nx.connected_components(star))
    if len(components) != 1:
        bad_stars[digits(s)] = components

    link = {t - s for t in faces if s <= t}
    vertices = frozenset().union(*link)
    # In a downward-closed link, checking all single deletions suffices for minimality.
    obstructions = [digits(m) for m in subsets(vertices)
                    if len(m) >= 3 and m not in link
                    and all(m - {v} in link for v in m)]
    if obstructions:
        bad_links[digits(s)] = obstructions

print("face counts by cardinality:", counts)
print("faces with disconnected induced facet stars:", bad_stars)
print("nonflag links, with all minimal nonfaces of size >= 3:", bad_links)
print("fd:", 1 + max((len(s) for s in faces if digits(s) in bad_links), default=-1))
```
