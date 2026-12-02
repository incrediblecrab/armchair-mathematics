```python
import ctypes.util
import importlib.util
import itertools
import shutil
import networkx as nx
from collections import Counter

print("generators:", {x: shutil.which(x) for x in
      ("geng", "nauty-geng", "genreg", "snarkhunter", "shortg", "nauty-shortg", "g++", "clang++")})
print("libraries:", {x: ctypes.util.find_library(x) for x in ("nauty", "bliss")})
print("modules:", {x: bool(importlib.util.find_spec(x)) for x in
      ("pynauty", "igraph", "pysat", "numba", "rdkit")})

# An 18-vertex kernel with a bridge: join the subdivision vertices of two cubes.
G = nx.Graph()
for off in (0, 9):
    for u in range(8):
        for bit in (1, 2, 4):
            v = u ^ bit
            if u < v and (u, v) != (0, 1):
                G.add_edge(off + u, off + v)
    G.add_edges_from([(off, off + 8), (off + 1, off + 8)])
G.add_edge(8, 17)
assert len(G) == 18 and all(d == 3 for _, d in G.degree())
assert list(nx.bridges(G)) in ([(8, 17)], [(17, 8)])

# O(-1) means nine black vertices, all in the old kernel, with a white port.
# Try every balanced old-vertex mask once, sharing it between distinguished edges.
E = {tuple(sorted(e)) for e in G.edges()}
pending = set(E)
witness = {}
A = [sum(1 << v for v in G[u]) for u in range(18)]
for B in itertools.combinations(range(18), 9):
    m = sum(1 << u for u in B)
    same = [(A[u] & (m if (m >> u) & 1 else ~m)).bit_count() for u in range(18)]
    bad = {u for u in range(18) if same[u] > 1}
    if len(bad) > 2:
        continue
    for u, v in tuple(pending):
        bu, bv = (m >> u) & 1, (m >> v) & 1
        if not (bu or bv) or bad - {u, v}:
            continue
        if max(same[u] - (bu == bv) + (bu == 0),
               same[v] - (bu == bv) + (bv == 0)) <= 1:
            witness[u, v] = m
            pending.remove((u, v))
    if not pending:
        break

# Recheck each witness on the actual subdivided graph, including the parent edge.
for (u, v), m in witness.items():
    H = G.copy()
    H.remove_edge(u, v)
    H.add_edges_from([(u, 18), (v, 18), (18, 19)])
    black = m | (1 << 19)
    assert m.bit_count() == 9
    assert all(sum(((black >> i) & 1) == ((black >> j) & 1) for j in H[i]) <= 1
               for i in range(19))
print("two-cube kernel:", len(E), "edges;", len(witness), "certified L; missing:", sorted(pending))
print("bridge O(-1) black mask, bit i = vertex i:", hex(witness[8, 17]) if (8, 17) in witness else None)
```
