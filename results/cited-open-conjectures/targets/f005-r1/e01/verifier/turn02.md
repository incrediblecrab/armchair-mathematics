```python
from itertools import combinations
from string import ascii_uppercase
import networkx as nx

# The first run omitted L=0349. Keep the construction's labels explicit.
data = """A=0127 B=0257 C=1237 D=0258 E=1367 F=0568 G=1368
          H=0368 I=1568 J=0348 K=1569 L=0349 M=1459 N=3459"""
F = {a: frozenset(s) for a, s in (entry.split("=") for entry in data.split())}
assert set(F) == set(ascii_uppercase[:14]) and len(set(F.values())) == 14

def subsets(s):
    for k in range(len(s) + 1):
        yield from map(frozenset, combinations(sorted(s), k))

def name(s):
    return "".join(sorted(s)) or "empty"

faces = {s for f in F.values() for s in subsets(f)}
maximal = {s for s in faces if not any(s < t for t in faces)}
assert maximal == set(F.values())
d, = {len(s) for s in maximal}
V = frozenset().union(*maximal)
print("facets:", " ".join(f"{a}={name(f)}" for a, f in F.items()))
print("vertices:", name(V), "dimension:", d - 1, "Hirsch bound:", len(V) - d)

G = nx.Graph()
G.add_nodes_from(F)
G.add_edges_from((a, b) for a, b in combinations(F, 2) if len(F[a] & F[b]) == d - 1)
print("dual edges:", " ".join(a + b for a, b in sorted(G.edges())))
dist = dict(nx.all_pairs_shortest_path_length(G))
print("A layers:", ["".join(sorted(a for a, j in dist["A"].items() if j == i))
                    for i in range(max(dist["A"].values()) + 1)])
print("A to N:", dist["A"].get("N"), "diameter:",
      max(max(row.values()) for row in dist.values()) if nx.is_connected(G) else "disconnected")

bad_stars, bad_links = {}, {}
counts = [0] * (d + 1)
for s in sorted(faces, key=lambda x: (len(x), name(x))):
    counts[len(s)] += 1
    star = G.subgraph([a for a, f in F.items() if s <= f])
    components = sorted("".join(sorted(c)) for c in nx.connected_components(star))
    if len(components) != 1:
        bad_stars[name(s)] = components

    link = {t for t in faces if t.isdisjoint(s) and (t | s) in faces}
    lv = frozenset().union(*link)
    large_minimal_nonfaces = [name(m) for m in subsets(lv)
                              if len(m) >= 3 and m not in link
                              and all(m - {v} in link for v in m)]
    if large_minimal_nonfaces:
        bad_links[s] = large_minimal_nonfaces

print("face counts by cardinality:", counts)
print("disconnected induced facet stars:", bad_stars)
print("nonflag links and their large minimal nonfaces:",
      {name(s): obs for s, obs in bad_links.items()})
print("fd:", 1 + max(map(len, bad_links), default=-1))
```
