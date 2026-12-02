```python
import itertools as it
import shutil
import importlib.util
import ctypes.util
from collections import Counter
import networkx as nx
import numpy as np

print("generators/tools:", {s: shutil.which(s) for s in
      ("genreg", "geng", "nauty-geng", "shortg", "nauty-shortg", "g++", "clang++")})
print("canonical labeling:", {s: importlib.util.find_spec(s) is not None
      for s in ("pynauty", "igraph", "rdkit", "sage", "rustworkx")})
print("native libraries:", {s: ctypes.util.find_library(s) for s in ("nauty", "bliss")})

def direct_cap(G, port):
    states = Counter()
    for m in range(1 << len(G)):
        bit = lambda v: (m >> v) & 1
        if all(sum(bit(u) == bit(v) for u in G[v]) + (v == port and bit(v) == 1) <= 1
               for v in G):
            states["S" if bit(port) else "O", 2*m.bit_count()-len(G)] += 1
    return states

L = nx.complete_bipartite_graph(3, 3)
L.remove_edge(0, 3)
L.add_edges_from([(0, 6), (3, 6)])
R = nx.disjoint_union(L, L)
R.add_edges_from([(6, 14), (13, 14)])
print("explicit cap states at black parent:", direct_cap(L, 6), direct_cap(R, 14))

# First exercise the deletion test on Petersen dot products of order 18.
P = nx.petersen_graph()
e = (0, 1)
Q = P.copy()
Q.remove_nodes_from(e)
stubs = [[v+10 for v in P[u] if v not in e] for u in e]
seeds = []
for f in P.edges():
    if set(e) & set(f):
        continue
    for i, j in it.product(range(2), repeat=2):
        G = nx.compose(P, nx.relabel_nodes(Q, lambda v: v+10))
        G.remove_edges_from([e, f])
        G.add_edges_from(zip(e, stubs[0][::1-2*i]))
        G.add_edges_from(zip(f, stubs[1][::1-2*j]))
        G = nx.convert_node_labels_to_integers(G, ordering="sorted")
        assert len(G) == 18 and all(d == 3 for _, d in G.degree())
        if not any(nx.is_isomorphic(G, H) for H in seeds):
            seeds.append(G)

def even_factor_exists(G):
    def rec(left, matched):
        if not left:
            F = G.copy()
            F.remove_edges_from(matched)
            return nx.is_bipartite(F)
        u = min(left, key=lambda v: len(left.intersection(G[v])))
        return any(rec(left-{u,v}, matched+[(u,v)]) for v in G[u] if v in left)
    return rec(set(G), [])

def block_masks(G, x):
    vs = sorted(set(G)-{x})
    ix = {v:i for i,v in enumerate(vs)}
    m = np.arange(1 << len(vs), dtype=np.uint32)
    for v in vs:
        s = (m >> ix[v]) & 1
        same = sum(((m >> ix[u]) & 1) == s for u in G[v] if u != x)
        m = m[same <= 1]
    result = []
    for z in map(int, m):
        spin = {v: 2*((z >> ix[v]) & 1)-1 for v in G[x]}
        free = {v: all(((z >> ix[u]) ^ (z >> ix[v])) & 1 for u in G[v] if u != x)
                for v in G[x]}
        result.append((2*z.bit_count()-len(vs), spin, free))
    return result

def has_state(rows, a, b, c, rset, same, target):
    for w, t, free in rows:
        if (t[a] == 1) != same or (same and not free[a]):
            continue
        def weights(v):
            if v not in rset:
                return (-t[v],)
            return (t[v], -t[v]) if free[v] else (t[v],)
        if any(w+p+q == target for p in weights(b) for q in weights(c)):
            return True
    return False

for G in seeds:
    colorable = even_factor_exists(G)
    print("seed", nx.to_graph6_bytes(G, header=False).strip().decode(),
          "3-edge-colorable", colorable)
    if colorable:
        continue
    aut = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    seen, counts, cache = set(), Counter(), {}
    for x in G:
        block = G.copy()
        block.remove_node(x)
        if not nx.is_connected(block):
            continue
        for a in G[x]:
            b,c = sorted(set(G[x])-{a})
            for rs in ((), (b,), (c,), (b,c)):
                if (x,a,rs) in seen:
                    continue
                seen.update((g[x],g[a],tuple(sorted(g[v] for v in rs))) for g in aut)
                if x not in cache:
                    cache[x] = block_masks(G,x)
                rows = cache[x]
                L_ok = has_state(rows,a,b,c,rs,False,-1)
                R_ok = not L_ok and has_state(rows,a,b,c,rs,False,1) and has_state(rows,a,b,c,rs,True,-1)
                counts["L" if L_ok else "R-only" if R_ok else "neither"] += 1
                if not (L_ok or R_ok):
                    print("unresolved arm:", x,a,b,c,rs)
    print("automorphisms",len(aut),"decorated deletion orbits",dict(counts))
```
