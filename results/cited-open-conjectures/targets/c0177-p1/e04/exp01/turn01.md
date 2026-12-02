```python
import itertools as it
import shutil
import importlib.util
from collections import Counter
import networkx as nx

print("executables:", {x: shutil.which(x) for x in
      ("geng", "nauty-geng", "genreg", "g++", "clang++")})
print("modules:", {x: importlib.util.find_spec(x) is not None for x in
      ("pynauty", "igraph", "pysat")})

P = list(it.permutations(range(3)))
ij = [(0, 1), (0, 2), (1, 2)]
radii = (1, 1, 2, 3)

def signatures(g, root):
    ports = sorted(g[root])
    h = g.copy()
    h.remove_node(root)
    if not nx.is_connected(h):
        return None
    ds = dict(nx.all_pairs_shortest_path_length(h))
    verts = list(h)
    sig = set()
    for assignment in it.product(range(4), repeat=len(verts)):
        col = dict(zip(verts, assignment))
        if any(col[u] == col[v] and ds[u][v] <= radii[col[u]]
               for u, v in it.combinations(verts, 2)):
            continue
        def nearest(p, k):
            return min([radii[k]] + [ds[p][v] for v in verts if col[v] == k])
        sig.add(tuple((col[p], nearest(p, 2), nearest(p, 3)) for p in ports))
    return frozenset(sig), tuple(tuple(h.has_edge(a, b) for b in ports) for a in ports)

def orient(s, adj, perm):
    return (frozenset(tuple(t[i] for i in perm) for t in s),
            tuple(tuple(adj[i][j] for j in perm) for i in perm))

def key(s, adj):
    return adj, tuple(sorted(s))

def compatible(t, a, u, b):
    if any(x[0] == y[0] or x[1] + y[1] < 2 or x[2] + y[2] < 3
           for x, y in zip(t, u)):
        return False
    return not any((t[i][0] == t[j][0] == 3 and b[i][j]) or
                   (u[i][0] == u[j][0] == 3 and a[i][j]) for i, j in ij)

types = {}
bases = Counter()
for g in nx.graph_atlas_g():
    if len(g) not in (4, 6) or not nx.is_connected(g) or set(dict(g.degree()).values()) != {3}:
        continue
    bases[len(g)] += 1
    for v in g:
        z = signatures(g, v)
        if z is not None:
            k = min(key(*orient(*z, p)) for p in P)
            types[k] = z

good = bad = 0
for (s, a), (u, b) in it.combinations_with_replacement(types.values(), 2):
    for p in P:
        w, d = orient(u, b, p)
        if any(compatible(t, a, x, d) for t in s for x in w):
            good += 1
        else:
            bad += 1
print("base counts:", dict(bases), "signature types (sizes):", sorted(len(s) for s, a in types.values()))
print("through base order 6: compatible matchings =", good, "incompatible =", bad)
```
