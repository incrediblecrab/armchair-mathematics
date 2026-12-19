```python
from collections import Counter
from itertools import combinations, permutations
from importlib.util import find_spec
from shutil import which
import networkx as nx
from pysat.solvers import Solver

print("Census tools:", {x: which(x) for x in
      ("geng", "nauty-geng", "genreg", "shortg", "nauty-shortg")})
print("Canonical labellers:", {x: find_spec(x) is not None for x in
      ("pynauty", "igraph", "rdkit")})

F = nx.from_graph6_bytes(b"FFqbG")
print("FFqbG:", sorted(F.edges()), sorted(F.degree()), "bridges", list(nx.bridges(F)))

def cover_spec(G):
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    uf = nx.utils.UnionFind(G)
    tree, chords = [], []
    for u, v in edges:
        if uf[u] == uf[v]:
            chords.append((u, v))
        else:
            tree.append((u, v))
            uf.union(u, v)
    assert len(tree) == len(G)-1
    return tree, chords

def lift(n, tree, chords, mask):
    H = nx.Graph()
    H.add_nodes_from(range(2*n))
    for (u, v), flip in ([(e, 0) for e in tree] +
                         [(e, (mask >> i) & 1) for i, e in enumerate(chords)]):
        for s in range(2):
            H.add_edge(2*u+s, 2*v+(s ^ flip))
    return H

def check(G, c, k):
    return (len(c) == len(G) and all(0 <= x < k for x in c)
            and all(c[u] != c[v] for u, v in G.edges())
            and all(len({c[w] for w in G[v]}) == 2 for v in G))

def four(G):
    def x(v, a): return 1 + 4*v + a
    C = []
    for v in G:
        C.append([x(v, i) for i in range(4)])
        C.extend([-x(v, i), -x(v, j)] for i, j in combinations(range(4), 2))
        a, b, d = sorted(G[v])
        C.extend([-x(a, i), -x(b, i), -x(d, i)] for i in range(4))
        C.extend([-x(a, i), -x(b, j), -x(d, k)]
                 for i, j, k in permutations(range(4), 3))
    for a, b in G.edges():
        C.extend([-x(a, i), -x(b, i)] for i in range(4))
    C += [[x(0, 0)], [x(min(G[0]), 1)]]
    with Solver(name="g3", bootstrap_with=C) as S:
        if not S.solve():
            return None
        M = set(S.get_model())
    c = [next(i for i in range(4) if x(v, i) in M) for v in range(len(G))]
    assert check(G, c, 4)
    return c

def unrestricted(G):
    # Equivalence relations on n vertices represent exactly the partitions
    # into at most n labels. On each neighbour triple exactly one pair is equal.
    n = len(G)
    eq = {p: i for i, p in enumerate(combinations(range(n), 2), 1)}
    def e(u, v): return eq[min(u, v), max(u, v)]
    C = [[-e(u, v)] for u, v in G.edges()]
    for a, b, c in combinations(range(n), 3):
        p, q, r = e(a,b), e(b,c), e(a,c)
        C.extend(([-p,-q,r], [-p,-r,q], [-q,-r,p]))
    for v in G:
        a, b, c = G[v]
        p, q, r = e(a,b), e(b,c), e(a,c)
        C.extend(([p,q,r], [-p,-q], [-p,-r], [-q,-r]))
    with Solver(name="g3", bootstrap_with=C) as S:
        if not S.solve():
            return None
        M = set(S.get_model())
    c = [min([v] + [u for u in range(v) if e(u,v) in M]) for v in range(n)]
    assert check(G, c, n)
    return c

# GP(7,2) has no bridges. Every lifted edge lies on the lift of a
# base cycle, so no cover can contain the single-port bridgeless FFqbG.
G = nx.Graph()
for i in range(7):
    G.add_edges_from(((i, (i+1)%7), (i, 7+i), (7+i, 7+(i+2)%7)))
assert not list(nx.bridges(G))
assert four(G) is None and unrestricted(G) is None
T, D = cover_spec(G)
print("GP(7,2) tree:", T, "ordered chords:", D)
counts, rejections = Counter(), []
for m in range(1, 1 << len(D)):
    H = lift(len(G), T, D, m)
    assert nx.is_connected(H) and all(d == 3 for _, d in H.degree())
    if four(H) is not None:
        counts["four-colour witness verified"] += 1
    else:
        c = unrestricted(H)
        rejections.append(m)
        if c is None:
            counts["unrestricted UNSAT"] += 1
        else:
            print("HIT: GP(7,2), mask", m, "upper witness", c, flush=True)
            counts["candidate"] += 1
print("GP(7,2) exact mask counts:", dict(counts), "four-reject masks:", rejections)
```
