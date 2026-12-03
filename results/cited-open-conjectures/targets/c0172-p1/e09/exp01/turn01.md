```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import networkx as nx

def color_tables(n):
    words = [()]
    for _ in range(n):
        words = [w + (c,) for w in words
                 for c in range(min(3, max(w, default=-1) + 1) + 1)]
    full = (1 << len(words)) - 1
    neq = {(i, j): sum(1 << k for k, w in enumerate(words) if w[i] != w[j])
           for i, j in combinations(range(n), 2)}
    @lru_cache(None)
    def rainbow(S):
        m = full
        for e in combinations(S, 2):
            m &= neq[e]
        return m
    return full, rainbow

def control():
    G = nx.complete_bipartite_graph(2, 4)
    G.add_edges_from([(2, 3), (4, 5)])
    stars = [tuple(G[x]) for x in range(2, 6)]
    triples = list(combinations(range(2, 6), 3))
    for q in (4, 5):
        h = Counter()
        for w in product(range(q), repeat=6):
            def seen(S):
                return len({w[i] for i in S})
            if all(seen(s) == 3 for s in stars):
                h["low"] += 1
                for T in triples:
                    h[T] += seen(T) == 3
            if all(seen(G[x]) >= min(3, len(G[x])) for x in G):
                h["all"] += 1
        print("control", q, "protected maps", h["low"], "triple counts",
              [h[T] for T in triples], "full maps", h["all"])
        assert h["all"] == (0 if q == 4 else 720)
control()

# Delete the marked target, take every Atlas graph on the remaining
# vertices (including disconnected ones), then restore every possible star.
atlas = nx.graph_atlas_g()
for n in range(5, 9):
    full, rainbow = color_tables(n)
    v = n - 1
    counts, groups, examples = Counter(), Counter(), []
    for idx, A in enumerate(atlas):
        if len(A) != v or not nx.check_planarity(A)[0]:
            continue
        comps = list(nx.connected_components(A))
        auts, used = None, set()
        for d in (4, 5):
            if A.number_of_edges() + d > 3*n-6:
                continue
            for S in combinations(range(v), d):
                if not all(set(S) & comp for comp in comps):
                    continue
                counts["connected_extensions", d] += 1
                P = []
                m = full
                for x in range(v):
                    N = tuple(sorted(A[x])) + ((v,) if x in S else ())
                    if len(N) in (2, 3):
                        P.append((x, N))
                        m &= rainbow(N)
                if any(m & rainbow(T) for T in combinations(S, 3)):
                    continue
                if S in used:
                    continue
                if auts is None:
                    auts = list(nx.isomorphism.GraphMatcher(A, A).isomorphisms_iter())
                used.update(tuple(sorted(a[x] for x in S)) for a in auts)
                G = A.copy()
                G.add_node(v)
                G.add_edges_from((v, x) for x in S)
                if not nx.check_planarity(G)[0]:
                    continue
                counts["planar_blocked_pointed_iso", d] += 1
                # A nonminimal protected set can forbid a completion that a
                # minimal one permits. Retain every inclusion-minimal blocker.
                mins = []
                for k in range(len(P)+1):
                    for I in combinations(range(len(P)), k):
                        Z = frozenset(I)
                        if any(Q <= Z for Q in mins):
                            continue
                        b = full
                        for i in I:
                            b &= rainbow(P[i][1])
                        if not any(b & rainbow(T) for T in combinations(S, 3)):
                            mins.append(Z)
                            groups[d, k, bool(b), nx.is_biconnected(G)] += 1
                if len(examples) < 10:
                    examples.append((idx, S, [tuple(sorted(P[i][0] for i in I))
                                              for I in mins]))
    print("order", n, "counts", dict(sorted(counts.items())),
          "minimal blockers (degree,#guards,H-colorable,biconnected)",
          dict(sorted(groups.items())), "first Atlas(G-v),N(v),guards", examples,
          flush=True)
```
