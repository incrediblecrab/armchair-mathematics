```python
from itertools import combinations, product, permutations
from collections import Counter
from importlib.util import find_spec
from shutil import which
import networkx as nx

# Petersen = KG(5,2); vertex labels are the two digits of the subset.
V = [''.join(p) for p in combinations('12345', 2)]
P = nx.Graph()
P.add_nodes_from(V)
P.add_edges_from((u, v) for u, v in combinations(V, 2) if set(u).isdisjoint(v))
deleted = ('12', '34')
K = P.subgraph([v for v in V if v not in deleted]).copy()
ports = tuple(v for u in deleted for v in sorted(P[u]) if v in K)
assert len(set(ports)) == 4 and K.subgraph(ports).number_of_edges() == 0
R = (1, 1, 2, 3)

def distances(G, order):
    d = dict(nx.all_pairs_shortest_path_length(G))
    return [[d[u][v] for v in order] for u in order]

def valid(x, d):
    return all(x[i] != x[j] or d[i][j] > R[x[i]]
               for i, j in combinations(range(len(x)), 2))

order = tuple(sorted(K))
d = distances(K, order)
full_d = distances(P, order + deleted)
core = [x for x in product(range(4), repeat=8) if valid(x, d)]
profiles = Counter(
    tuple(min([R[c]] + [d[order.index(p)][i] for i in range(8) if x[i] == c])
          for p in ports for c in range(4))
    for x in core
)
restored = sum(any(valid(x + y, full_d) for y in product(range(4), repeat=2))
               for x in core)
assert restored == 0
aut = {tuple(ports.index(f[p]) for p in ports)
       for f in nx.isomorphism.GraphMatcher(K, K).isomorphisms_iter()}
reps = sorted({min(tuple(m[a[i]] for i in range(4)) for a in aut)
               for m in permutations(range(4))})
print("core order:", order, "ports:", ports, "edges:", sorted(K.edges()))
print("labelled core colourings:", len(core), "distinct joint profiles:", len(profiles),
      "profile multiplicity histogram:", sorted(Counter(profiles.values()).items()))
print("core colourings surviving restoration:", restored)
print("port action order:", len(aut), "matching representatives:", reps)
print("executables:", {s: which(s) for s in
      ('nauty-geng', 'geng', 'genreg', 'nauty-labelg', 'labelg', 'g++', 'clang++')})
print("modules:", {s: find_spec(s) is not None for s in ('pynauty', 'igraph', 'pysat')})
```
