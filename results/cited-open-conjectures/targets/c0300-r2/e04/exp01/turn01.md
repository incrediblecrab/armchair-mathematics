```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Generate connected simple cubic cores by discovery order. New neighbors of
# the current vertex get consecutive fresh labels; old neighbors are branched on.
def cores(n):
    adj = [0] * n
    buckets = {}
    def visit(v, fresh):
        if v == n:
            key = tuple(sorted(
                tuple(sorted((adj[i] & adj[j]).bit_count() for j in range(n) if j != i))
                for i in range(n)))
            G = nx.Graph()
            G.add_nodes_from(range(n))
            G.add_edges_from((i, j) for i in range(n) for j in range(i)
                             if adj[i] >> j & 1)
            bucket = buckets.setdefault(key, [])
            if not any(nx.is_isomorphic(G, H) for H in bucket):
                bucket.append(G)
            return
        if v == fresh:
            return
        need = 3 - adj[v].bit_count()
        old = [i for i in range(v + 1, fresh)
               if not (adj[v] >> i & 1) and adj[i].bit_count() < 3]
        for k in range(max(0, need - (n - fresh)), min(need, len(old)) + 1):
            end = fresh + need - k
            for subset in combinations(old, k):
                targets = subset + tuple(range(fresh, end))
                for i in targets:
                    adj[i] ^= 1 << v
                    adj[v] ^= 1 << i
                visit(v + 1, end)
                for i in targets:
                    adj[i] ^= 1 << v
                    adj[v] ^= 1 << i
    visit(0, 1)
    return [G for bucket in buckets.values() for G in bucket]

def dihedral(f):
    return min(g[i:] + g[:i] for g in (f, f[::-1]) for i in range(len(f)))

# On a cubic graph the two cyclic orders at each vertex exhaust the choices.
# Fix one order up to global reversal; retain sphere embeddings by Euler's formula.
def facial_cycles(G):
    n = len(G)
    nbr = [tuple(G[v]) for v in range(n)]
    darts = {(v, u) for v in G for u in G[v]}
    faces = set()
    for flips in range(0, 1 << n, 2):
        rot = [r[::-1] if flips >> v & 1 else r for v, r in enumerate(nbr)]
        step = {(u, v): (v, r[(i + 1) % 3])
                for v, r in enumerate(rot) for i, u in enumerate(r)}
        todo = darts.copy()
        walks = []
        while todo:
            d = next(iter(todo))
            walk = []
            while d in todo:
                todo.remove(d)
                walk.append(d[0])
                d = step[d]
            walks.append(tuple(walk))
        if n - G.number_of_edges() + len(walks) == 2:
            assert all(len(set(f)) == len(f) for f in walks)
            faces.update(map(dihedral, walks))
    return sorted(faces)

def edge(a, b):
    return (min(a, b), max(a, b))

def independent_masks(G):
    sets = [0]
    for v in range(len(G)):
        earlier = sum(1 << u for u in G[v] if u < v)
        sets += [s | (1 << v) for s in sets if not (s & earlier)]
    return sets

pent_sets = [s for s in range(32)
             if all(not ((s >> i & 1) and (s >> ((i + 1) % 5) & 1))
                    for i in range(5))]
loss = [2 - max(s.bit_count() for s in pent_sets if not (s & p))
        for p in range(32)]

def exact_minimum(H, n):
    masks = independent_masks(H)
    N = len(H)
    # At fixed port mask adding a core vertex never increases loss.
    closed = [(1 << v) | sum(1 << u for u in H[v]) for v in range(n)]
    sets = [s for s in masks if all(s & b for b in closed)]
    A = ((np.asarray(sets, dtype=np.int64)[None, :]
          >> np.arange(N)[:, None]) & 1).astype(float)
    c = [loss[s >> n] for s in sets]
    r = linprog(c, A_ub=-A, b_ub=np.full(N, -3/8),
                A_eq=np.ones((1, len(sets))), b_eq=[1], method="highs-ds")
    if not r.success:
        raise RuntimeError((r.message, sorted(H.edges())))
    rat = lambda x: F(float(x)).limit_denominator(10**7)
    p = [(s, rat(x)) for s, x in zip(sets, r.x) if x > 0]
    assert sum(x for _, x in p) == 1
    assert all(sum(x for s, x in p if s >> v & 1) >= F(3, 8) for v in H)
    upper = sum(x * loss[s >> n] for s, x in p)
    w = [rat(-z) for z in r.ineqlin.marginals]
    assert min(w) >= 0
    if not any(w):
        lower = F(min(loss[s >> n] for s in masks))
    else:
        D = lcm(*(x.denominator for x in w))
        W = [int(x * D) for x in w]
        tD = min(D * loss[s >> n] - sum(x for v, x in enumerate(W) if s >> v & 1)
                 for s in masks)
        lower = (F(tD) + F(3, 8) * sum(W)) / D
    assert lower == upper, (lower, upper)
    return upper, p, w

def joined_check(H, n, w):
    J = H.copy()
    for i in range(5):
        J.add_edge(n + i, n + 5 + i)
        J.add_edge(n + 5 + i, n + 5 + (i + 1) % 5)
    assert nx.check_planarity(J)[0] and not any(nx.triangles(J).values())
    assert all(d == 3 for _, d in J.degree()) and not nx.number_of_selfloops(J)
    weights = w + [F(1)] * 5
    D = lcm(*(x.denominator for x in weights))
    W = [int(x * D) for x in weights]
    # Independent enumeration on the joined graph, not the patch LP columns.
    S = independent_masks(J)
    aw, witness = max((sum(x for v, x in enumerate(W) if s >> v & 1), s) for s in S)
    return dict(edges=sorted(J.edges()), independent_sets=len(S),
                alpha=max(s.bit_count() for s in S), weights=W,
                alpha_w=aw, attaining_mask=hex(witness),
                gap=3 * sum(W) - 8 * aw)

best = None
for n, known in [(4, 1), (6, 2), (8, 5), (10, 19)]:
    graphs = cores(n)
    assert len(graphs) == known, (n, len(graphs))
    hist = Counter()
    eligible_cores = 0
    face_count = 0
    for G in graphs:
        if not nx.check_planarity(G)[0] or not nx.is_biconnected(G):
            continue
        eligible_cores += 1
        aut = list(nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
        triangles = [{edge(i, j), edge(i, k), edge(j, k)}
                     for i, j, k in combinations(range(n), 3)
                     if G.has_edge(i, j) and G.has_edge(i, k) and G.has_edge(j, k)]
        for f in facial_cycles(G):
            if f != min(dihedral(tuple(a[v] for v in f)) for a in aut):
                continue
            face_count += 1
            L = len(f)
            e = [edge(f[i], f[(i + 1) % L]) for i in range(L)]
            if any(not t.intersection(e) for t in triangles):
                continue
            perms = {tuple(e.index(edge(a[u], a[v])) for u, v in e)
                     for a in aut if dihedral(tuple(a[v] for v in f)) == f}
            for ix in combinations_with_replacement(range(L), 5):
                if any(tuple(sorted(g[i] for i in ix)) < ix for g in perms):
                    continue
                broken = {e[i] for i in ix}
                if any(t.isdisjoint(broken) for t in triangles):
                    continue
                H = G.copy()
                v = n
                for i in sorted(set(ix)):
                    u, z = f[i], f[(i + 1) % L]
                    H.remove_edge(u, z)
                    end = v + ix.count(i)
                    nx.add_path(H, [u, *range(v, end), z])
                    v = end
                assert v == n + 5 and not any(nx.triangles(H).values())
                opt, p, w = exact_minimum(H, n)
                hist[opt] += 1
                if best is None or opt > best:
                    best = opt
                    cert = joined_check(H, n, w)
                    assert (cert["gap"] > 0) == (opt > F(1, 8))
                    print("RECORD", str(opt), "core", sorted(G.edges()), "face", f,
                          "subdivisions", ix, "patch tickets",
                          [(hex(s), str(x)) for s, x in p], "joined", cert, flush=True)
                if opt > F(1, 8):
                    raise SystemExit("Strict counterexample certified.")
    print("order", n, "connected cubic cores", len(graphs),
          "planar biconnected cores", eligible_cores,
          "facial cycle orbits", face_count, "triangle-free placement orbits by exact loss",
          {str(k): v for k, v in sorted(hist.items())}, flush=True)
```
