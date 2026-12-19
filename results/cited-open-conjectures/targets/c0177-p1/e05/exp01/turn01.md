```python
import base64
import itertools as it
import shutil
import time
import zlib
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

print("Offline tools:", {s: shutil.which(s) for s in
      ("geng", "nauty-geng", "snarkhunter", "genreg", "drat-trim", "g++")}, flush=True)

def edge(u, v):
    return tuple(sorted((u, v)))

def deletion_orbits(G):
    E = sorted(edge(u, v) for u, v in G.edges())
    aut = list(nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    def orbits(items):
        unseen = set(items)
        out = []
        while unseen:
            x = min(unseen)
            orbit = {tuple(sorted(edge(f[u], f[v]) for u, v in x)) for f in aut}
            assert orbit <= unseen
            unseen -= orbit
            out.append((x, len(orbit)))
        return out
    L = orbits((e, f) for e, f in it.combinations(E, 2) if set(e).isdisjoint(f))
    R = orbits((e,) for e in E)
    return L, R

def exact_full_graph_test(G):
    nodelist = sorted(G)
    index = {v: i for i, v in enumerate(nodelist)}
    def x(v, c):
        return 1 + 4 * index[v] + c
    dist = dict(nx.all_pairs_shortest_path_length(G))
    radii = (1, 1, 2, 3)
    clauses = []
    for v in G:
        clauses.append([x(v, c) for c in range(4)])
        clauses.extend([-x(v, c), -x(v, d)] for c, d in it.combinations(range(4), 2))
    for u, v in it.combinations(nodelist, 2):
        for c, r in enumerate(radii):
            if dist[u].get(v, 1000) <= r:
                clauses.append([-x(u, c), -x(v, c)])
    with Solver(name="g3", bootstrap_with=clauses) as s:
        if not s.solve():
            return False
        model = set(s.get_model())
    classes = [[v for v in G if x(v, c) in model] for c in range(4)]
    assert sum(map(len, classes)) == len(G) and set.union(*map(set, classes)) == set(G)
    assert all(dist[u].get(v, 1000) > r for vs, r in zip(classes, radii)
               for u, v in it.combinations(vs, 2))
    return True

P = nx.petersen_graph()
L, R = deletion_orbits(P)
pilot = Counter()
for (cuts, multL), ((uv,), multR) in it.product(L, R):
    A = P.copy()
    A.remove_edges_from(cuts)
    lp = sum(cuts, ())
    u, v = uv
    rp = sorted((set(P[u]) | set(P[v])) - {u, v})
    B = P.copy()
    B.remove_nodes_from(uv)
    for p in it.permutations(rp):
        H = nx.compose(A, nx.relabel_nodes(B, lambda x: 10 + x))
        H.add_edges_from((a, 10 + b) for a, b in zip(lp, p))
        assert len(H) == 18 and nx.is_connected(H) and all(d == 3 for _, d in H.degree())
        sat = exact_full_graph_test(H)
        pilot["orbit cases", sat] += 1
        pilot["labelled cases", sat] += multL * multR
        if not sat:
            print("Petersen/Petersen candidate:", cuts, uv, p,
                  nx.to_graph6_bytes(H, header=False).strip().decode(), flush=True)
print("Petersen/Petersen edge-pair and edge orbit sizes:",
      [m for _, m in L], [m for _, m in R], "full-distance results:", dict(pilot), flush=True)

# Generate all bases offline. In BFS discovery order a cubic graph of girth
# >=5 starts with a fixed ten-vertex tree. Every later vertex introduces its
# previously undiscovered neighbours in consecutive positions.
def base_census(n):
    bit = [[0] * n for _ in range(n)]
    for j in range(n):
        for i in range(j):
            bit[i][j] = bit[j][i] = 1 << (j * (j - 1) // 2 + i)
    a = [0] * n
    seed = [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9)]
    start = 0
    for i, j in seed:
        a[i] |= 1 << j
        a[j] |= 1 << i
        start |= bit[i][j]
    seen, answer = set(), []
    stats = Counter()

    def expand(mask):
        r = mask
        while mask:
            b = mask & -mask
            r |= a[b.bit_length() - 1]
            mask ^= b
        return r

    def finished(code):
        stats["BFS encodings"] += 1
        if code in seen:
            return
        nb = [[j for j in range(n) if a[i] >> j & 1] for i in range(n)]
        # Cache the complete orbit of BFS encodings, not a hash invariant.
        for root in range(n):
            pos = [-1] * n
            pos[root] = 0
            order = [root]
            def images(i, key):
                if i == n:
                    seen.add(key)
                    return
                new = []
                for w in nb[order[i]]:
                    j = pos[w]
                    if j < 0:
                        new.append(w)
                    elif j > i:
                        key |= bit[i][j]
                m = len(order)
                for j in range(m, m + len(new)):
                    key |= bit[i][j]
                for perm in it.permutations(new):
                    for j, w in enumerate(perm, m):
                        pos[w] = j
                    order.extend(perm)
                    images(i + 1, key)
                    del order[m:]
                    for w in perm:
                        pos[w] = -1
            images(0, 0)
        assert code in seen
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from((i, j) for i in range(n) for j in nb[i] if i < j)
        stats["connected unlabelled"] += 1
        if not nx.has_bridges(G):
            answer.append(nx.to_graph6_bytes(G, header=False).strip())

    def grow(v, m, code):
        if v == m:
            if m == n:
                finished(code)
            return
        need = 3 - a[v].bit_count()
        if not need:
            grow(v + 1, m, code)
            return
        assert 1 <= need <= 2
        bad = expand(expand(expand(1 << v)))
        opts = [j for j in range(v + 1, m) if not (bad >> j & 1) and a[j].bit_count() < 3]
        for k in range(max(0, need - (n - m)), min(need, len(opts)) + 1):
            t = m + need - k
            for old in it.combinations(opts, k):
                if k == 2:
                    x, y = old
                    if a[x] >> y & 1 or a[x] & a[y]:
                        continue
                js = old + tuple(range(m, t))
                c = code
                for j in js:
                    a[v] |= 1 << j
                    a[j] |= 1 << v
                    c |= bit[v][j]
                grow(v + 1, t, c)
                for j in js:
                    a[v] ^= 1 << j
                    a[j] ^= 1 << v
    grow(4, 10, start)
    assert len(seen) == stats["BFS encodings"]
    return sorted(answer), stats

allbases = []
for n in (10, 12, 14, 16):
    t = time.monotonic()
    bases, stats = base_census(n)
    allbases.extend(bases)
    orbits = [deletion_orbits(nx.from_graph6_bytes(s)) for s in bases]
    print("order", n, "bridgeless bases", len(bases), "generation", dict(stats),
          "deletion orbits (edge pairs, adjacent vertices)",
          (sum(len(l) for l, r in orbits), sum(len(r) for l, r in orbits)),
          "seconds", round(time.monotonic()-t, 2), flush=True)
print("Base catalogue (base64 of zlib-compressed newline-delimited graph6):",
      base64.b64encode(zlib.compress(b"\n".join(allbases), 9)).decode(), flush=True)
```
