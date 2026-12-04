```python
from collections import Counter
from itertools import product
from shutil import which
import networkx as nx

# H is not explicitly labeled in the log. Start with the graph6 parent
# of its proper-only false lead; identify the other named parent separately.
parents = {
    "proper-only parent": b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G",
    "Walsh parent": b"QhfBKWFAWD`B?bA@b?GCFK_Nw??",
}
for name, code in parents.items():
    G = nx.from_graph6_bytes(code)
    planar, E = nx.check_planarity(G)
    assert planar
    seen = set()
    faces = [tuple(E.traverse_face(u, v, seen))
             for u in G for v in E[u] if (u, v) not in seen]
    assert len(faces) == 2*len(G)-4 and all(len(f) == 3 for f in faces)
    print(name, code.decode(), "degrees", [G.degree(v) for v in G])
    for h in G:
        rim = list(E.neighbors_cw_order(h))
        if len(rim) < 6:
            continue
        paths = [tuple((rim+rim)[i:i+4]) for i in range(len(rim))
                 if not G.has_edge(rim[i], rim[(i+3) % len(rim)])]
        V = sorted(set(G)-{h})
        F = [sum(1 << V.index(v) for v in f) for f in faces if h not in f]
        # Distinct unions of marked faces are exactly the realizable touched
        # sets: marking every face contained in such a union preserves it.
        unions = {0}
        for f in F:
            unions.update([t | f for t in unions])
        print(" delete", h, "rim", rim, "legal starts", [p[0] for p in paths],
              "distinct maximal markings", len(unions))

# Directly check the interface rather than assuming a boundary vertex
# must already be satisfied in the old disk. Hub=4, face centers=5..8.
P = nx.Graph()
for i in range(4):
    j = (i+1) % 4
    P.add_edges_from([(i,j),(i,4),(j,4),(5+i,i),(5+i,j),(5+i,4)])
N = [tuple(P[v]) for v in range(9)]
internal, standalone = set(), Counter()
for c in product(range(4), repeat=9):
    if all(len({c[w] for w in N[v]}) >= min(3,len(N[v])) for v in range(4,9)):
        internal.add(c[:4])
        if all(len({c[w] for w in N[v]}) >= 3 for v in range(4)):
            standalone[c[:4]] += 1
def canon(t):
    return tuple(list(dict.fromkeys(t)).index(x) for x in t)
assert internal == set(standalone)
print("pocket (tuple orbit, standalone extensions per tuple) -> number of tuples:",
      sorted(Counter((canon(t), n) for t,n in standalone.items()).items()))
print("local compiler availability:", {x: bool(which(x)) for x in ("c++","g++","clang++")})
```
