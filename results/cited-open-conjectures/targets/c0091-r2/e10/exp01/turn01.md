```python
import os, shutil, itertools as it, importlib.util, ctypes.util
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose3

tools = ("snarkhunter", "genreg", "minibaum", "geng", "nauty-geng",
         "shortg", "nauty-shortg", "dreadnaut", "bliss", "g++", "clang++")
print("tools:", {t: shutil.which(t) for t in tools if shutil.which(t)})
print("libraries:", {t: ctypes.util.find_library(t) for t in ("nauty", "bliss")})
print("modules:", {t: bool(importlib.util.find_spec(t))
                   for t in ("pynauty", "igraph", "sage", "numba")})
for root, dirs, files in os.walk("."):
    dirs[:] = [d for d in dirs if not d.startswith(".")]
    if root.count(os.sep) >= 3:
        dirs.clear()
    hits = [f for f in files if f.lower().endswith((".g6", ".s6", ".g6.gz", ".scd", ".scd.gz"))
            or any(t in f.lower() for t in ("cubic", "snarkhunter", "genreg", "nauty"))]
    if hits:
        print("local census/generator files:", root, hits[:40])

F = nx.from_graph6_bytes(b"FFqbG")
B = nx.from_graph6_bytes(b"UF???[?PK@@C?A?@????Fg?@_?GS??K?C?A_??WG")
assert sorted(dict(F.degree()).values()) == [2] + [3]*6
assert len(B) == 22 and nx.is_connected(B) and all(d == 3 for _, d in B.degree())

def partitions(prefix, n):
    if len(prefix) == n:
        yield prefix
    else:
        for x in range(max(prefix, default=-1) + 2):
            yield from partitions(prefix + (x,), n)

fp = [p for p in partitions((), 7) if all(p[u] != p[v] for u,v in F.edges())]
fv = [p for p in fp if all(len({p[x] for x in F[v]}) == 2 for v in F if F.degree(v) == 3)]
print("FFqbG proper partitions / satisfying all saturated vertices:", len(fp), len(fv))
assert not fv

def has_F(G):
    for u,v in list(nx.bridges(G)):
        G.remove_edge(u,v)
        sides = (nx.node_connected_component(G,u), nx.node_connected_component(G,v))
        G.add_edge(u,v)
        if any(len(S) == 7 and nx.is_isomorphic(G.subgraph(S), F) for S in sides):
            return True
    return False

def verify(G, c):
    return (len(c) == len(G) and all(c[u] != c[v] for u,v in G.edges())
            and all(len({c[w] for w in G[v]}) == 2 for v in G))

def four(G):
    def x(v,i): return 4*v+i+1
    C = []
    for v in G:
        C.append([x(v,i) for i in range(4)])
        C.extend([-x(v,i),-x(v,j)] for i,j in it.combinations(range(4),2))
    for u,v in G.edges():
        C.extend([-x(u,i),-x(v,i)] for i in range(4))
    bad = [(i,i,i) for i in range(4)] + list(it.permutations(range(4),3))
    for v in G:
        a,b,d = sorted(G[v])
        C.extend([-x(a,i),-x(b,j),-x(d,k)] for i,j,k in bad)
    with Glucose3(bootstrap_with=C) as s:
        if not s.solve():
            return None
        M = set(s.get_model())
    c = [next(i for i in range(4) if x(v,i) in M) for v in range(len(G))]
    assert verify(G,c)
    return c

def unrestricted(G):
    n = len(G)
    E = {(a,b): i for i,(a,b) in enumerate(it.combinations(range(n),2),1)}
    def eq(a,b): return E[min(a,b),max(a,b)]
    C = [[-eq(u,v)] for u,v in G.edges()]
    for a,b,d in it.combinations(range(n),3):
        p,q,r = eq(a,b),eq(a,d),eq(b,d)
        C.extend(([-p,-q,r],[-p,-r,q],[-q,-r,p]))
    for v in G:
        pairs = [eq(a,b) for a,b in it.combinations(G[v],2)]
        C.append(pairs)
        C.extend([-p,-q] for p,q in it.combinations(pairs,2))
    with Glucose3(bootstrap_with=C) as s:
        if not s.solve():
            return None
        M = set(s.get_model())
    U = nx.utils.UnionFind(range(n))
    unequal = list(G.edges())
    for v in G:
        (a,b), = [(a,b) for a,b in it.combinations(G[v],2) if eq(a,b) in M]
        d, = set(G[v]) - {a,b}
        U.union(a,b)
        unequal.append((a,d))
    assert all(U[a] != U[b] for a,b in unequal)
    roots = sorted({U[v] for v in G})
    c = [roots.index(U[v]) for v in range(n)]
    assert verify(G,c)
    return c

assert not has_F(B) and four(B) is None and unrestricted(B) is None
# First targeted shard: every two-distinct-edge augmentation of the
# exceptional FFqbG-free order-22 rejection, including adjacent edges.
counts = Counter()
rejections = []
for (a,b),(d,e) in it.combinations(sorted(B.edges()),2):
    G = B.copy()
    G.remove_edges_from([(a,b),(d,e)])
    G.add_edges_from([(a,22),(b,22),(d,23),(e,23),(22,23)])
    assert nx.is_connected(G) and len(G) == 24 and all(k == 3 for _,k in G.degree())
    kind = "adjacent" if {a,b} & {d,e} else "disjoint"
    if has_F(G):
        counts[kind,"FFqbG"] += 1
    elif four(G) is not None:
        counts[kind,"four witness"] += 1
    else:
        c = unrestricted(G)
        key = "unrestricted UNSAT" if c is None else "HIT"
        counts[kind,key] += 1
        g6 = nx.to_graph6_bytes(G, header=False).strip().decode()
        rejections.append(((a,b),(d,e),g6,key))
        if c is not None:
            print("COUNTEREXAMPLE:", g6, "colour vector:", c, flush=True)
assert sum(counts.values()) == 528
print("order-24 edge-pair choices (not isomorphism classes):", sorted(counts.items()))
print("FFqbG-free four rejections:", len(rejections), "first ten:", rejections[:10])
```
