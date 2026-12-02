```python
from itertools import combinations
from collections import Counter
from pathlib import Path
import networkx as nx

print("Local source files:", sorted(p.name for p in Path(".").iterdir()
                                    if p.is_file() and p.suffix.lower() in {".pdf", ".tex", ".g6"}))

# The supplied Figure 1 has no readable edges. Construct an explicit tight P
# and verify it, without assuming it is isomorphic to the pictured graph.
# Vertex 0 is the hub; triangle i has vertices a[i], b[i], c[i].
P = nx.Graph()
a, b, c = [range(j, 16, 3) for j in (1, 2, 3)]
for i in range(5):
    P.add_edges_from(combinations((a[i], b[i], c[i]), 2))
    P.add_edge(0, a[i])
for z, i, j in [(b[0], 1, 2), (c[0], 3, 4)]:
    P.add_edges_from([(z, c[i]), (b[i], c[j]), (b[j], z)])

ok, emb = nx.check_planarity(P)
common = max(len(set(P[u]) & set(P[v])) for u, v in combinations(P, 2))
assert ok and common <= 1
emb.check_structure()
N = [sum(1 << v for v in P[u]) for u in range(16)]
ind = [True] * (1 << 16)
five = []
poly = Counter()
for m in range(1 << 16):
    if m:
        u = (m & -m).bit_length() - 1
        rest = m ^ (1 << u)
        ind[m] = ind[rest] and not (N[u] & rest)
    if ind[m]:
        poly[m.bit_count()] += 1
        if m.bit_count() == 5:
            five.append(m)
assert max(poly) == 5
print("P:", sorted(tuple(sorted(e)) for e in P.edges()))
print("planar:", ok, "max common neighbors:", common, "independence coefficients:",
      [poly[i] for i in range(7)])

def mask(X):
    return sum(1 << x for x in set(X))

seen = set()
faces = [set(emb.traverse_face(u, v, seen)) for u, v in emb.edges if (u, v) not in seen]
def patch(D):
    d = mask(D)
    boundary = mask(set.union(*(f for f in faces if f.intersection(D))) - set(D))
    sets = [m for m in five if not m & d]
    assert sets
    traces = {m & boundary for m in sets}
    minimal = tuple(sorted(x for x in traces if not any(y != x and y & x == y for y in traces)))
    return (D, boundary, sets, minimal)

left = [patch((v,)) for v in sorted(P)]
right = [patch(e) for e in sorted(tuple(sorted(e)) for e in P.edges())]
for label, patches in [('vertex', left), ('edge', right)]:
    print(label, "counts by (boundary size, #five-sets, minimal trace sizes):")
    print(sorted(Counter((s.bit_count(), len(F), tuple(sorted(x.bit_count() for x in M)))
                         for D, s, F, M in patches).items()))
print("puncture pairs:", len(left)*len(right), "surviving empty-trace test:",
      sum(0 not in L[3] and 0 not in R[3] for L in left for R in right))
```
