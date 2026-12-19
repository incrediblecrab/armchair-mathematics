```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

def integerize(values):
    f = [F(float(x)).limit_denominator(10**6) if x else F(0) for x in values]
    d = lcm(*(x.denominator for x in f))
    return np.array([int(x * d) for x in f], dtype=object), d

def matchings(h, remaining):
    if not remaining:
        yield ()
        return
    u = min(remaining)
    for v in sorted(set(h[u]) & remaining):
        for rest in matchings(h, remaining - {u, v}):
            yield ((u, v),) + rest

edge_match = nx.isomorphism.categorical_edge_match("m", 1)
atlas = nx.graph_atlas_g()

def cores(b):
    if b == 2:
        h = nx.Graph()
        h.add_edge(0, 1, m=3)
        yield h
        return
    for h in atlas:
        if len(h) != b or not all(2 <= d <= 3 for _, d in h.degree()):
            continue
        if not nx.is_biconnected(h) or not nx.check_planarity(h)[0]:
            continue
        # A degree-two support vertex must belong to exactly one doubled edge.
        seen = []
        for matching in matchings(h, {v for v, d in h.degree() if d == 2}):
            g = h.copy()
            nx.set_edge_attributes(g, 1, "m")
            for u, v in matching:
                g[u][v]["m"] = 2
            if not any(nx.is_isomorphic(g, k, edge_match=edge_match) for k in seen):
                seen.append(g)
                yield g

def assignments(h, edges):
    idx = {e: i for i, e in enumerate(edges)}
    perms = {
        tuple(idx[tuple(sorted((p[u], p[v])))] for u, v in edges)
        for p in nx.isomorphism.GraphMatcher(h, h, edge_match=edge_match).isomorphisms_iter()
    }
    tri = [tuple(idx[e] for e in combinations(t, 2))
           for t in combinations(sorted(h), 3) if all(e in idx for e in combinations(t, 2))]
    opts = []
    for u, v in edges:
        m = h[u][v]["m"]
        opts.append([a for a in combinations_with_replacement((1, 2, 3), m)
                     if m == 1 or a[0] + a[1] >= 4])
    seen = set()
    for a in product(*opts):
        if a in seen or any(all(a[i][0] == 1 for i in t) for t in tri):
            continue
        seen.update(tuple(a[i] for i in p) for p in perms)
        yield a

def solve(b, edges, kinds):
    # Maximize the common marginal t. For t <= 1/2, length 2 requires
    # intersection >= 3t-1; length 3 requires intersection <= 1-2t.
    masks = [s for s in range(1 << b)
             if not any(k == (1,) and (s >> u & s >> v & 1)
                        for (u, v), k in zip(edges, kinds))]
    V = np.array([[(s >> v) & 1 for s in masks] for v in range(b)], dtype=int)
    E = np.vstack((np.r_[np.ones(len(masks), dtype=int), 0],
                   np.column_stack((V, -np.ones(b, dtype=int)))))
    rhs = np.r_[1, np.zeros(b, dtype=int)]
    U = [np.r_[np.zeros(len(masks), dtype=int), 2]]
    for (u, v), k in zip(edges, kinds):
        both = V[u] * V[v]
        if 2 in k:
            U.append(np.r_[-both, 3])
        if 3 in k:
            U.append(np.r_[both, 2])
    U = np.array(U)
    c = np.r_[np.zeros(len(masks), dtype=int), -1]
    r = linprog(c, A_ub=U, b_ub=np.ones(len(U)), A_eq=E, b_eq=rhs,
                bounds=(0, None), method="highs-ds")
    assert r.success, r.message
    x, d = integerize(r.x)
    yz, e = integerize(np.r_[r.ineqlin.marginals, r.eqlin.marginals])
    y, z = yz[:len(U)], yz[len(U):]
    assert min(x) >= 0 and np.array_equal(E @ x, rhs * d) and max(U @ x) <= d
    assert max(y) <= 0 and np.all(U.T @ y + E.T @ z <= c * e)
    assert (sum(y) + z[0]) * d == -x[-1] * e
    t = F(x[-1], d)
    if t >= F(3, 8):
        # Mix with the empty outcome and verify the requested fixed-marginal LP.
        den = 8 * x[-1]
        fixed = 3 * x
        fixed[0] += den - 3 * d
        assert min(fixed) >= 0 and 8 * fixed[-1] == 3 * den
        assert np.array_equal(E @ fixed, rhs * den) and max(U @ fixed) <= den
    return 1 / t, d, [(s, int(w)) for s, w in zip(masks, x[:-1]) if w]

def expand(b, edges, a):
    g = nx.Graph()
    g.add_nodes_from(range(b))
    n = b
    for (u, v), lengths in zip(edges, a):
        for ell in lengths:
            path = [u, *range(n, n + ell - 1), v]
            n += ell - 1
            g.add_edges_from(zip(path, path[1:]))
    assert g.number_of_edges() == sum(map(sum, a))
    assert nx.is_biconnected(g) and nx.check_planarity(g)[0]
    assert max(dict(g.degree()).values()) <= 3 and not any(nx.triangles(g).values())
    return g

def weight_certificate(g, q):
    maximal = list(nx.find_cliques(nx.complement(g)))
    M = np.zeros((len(maximal), len(g)), dtype=int)
    for i, I in enumerate(maximal):
        M[i, I] = 1
    r = linprog(-np.ones(len(g)), A_ub=M, b_ub=np.ones(len(M)),
                bounds=(0, None), method="highs-ds")
    assert r.success, r.message
    w, _ = integerize(r.x)
    w = [int(x) // gcd(*w) for x in w]
    A = max(sum(w[v] for v in I) for I in maximal)
    W = sum(w)
    assert min(w) >= 0 and F(W, A) == q
    print("expanded_edges", sorted(tuple(sorted(e)) for e in g.edges()),
          "n", len(g), "alpha", max(map(len, maximal)), "weights", w,
          "W", W, "A", A, "8A-3W", 8*A-3*W, flush=True)

for b in (2, 4, 6):
    hist = Counter()
    best = None
    ncores = 0
    for h in cores(b):
        ncores += 1
        edges = sorted(tuple(sorted(e)) for e in h.edges())
        cache = {}
        local = Counter()
        for a in assignments(h, edges):
            # In a valid parallel bundle, length 1 makes length 3 redundant.
            k = tuple((1,) if 1 in s else tuple(sorted(set(s))) for s in a)
            if k not in cache:
                cache[k] = solve(b, edges, k)
            q, d, atoms = cache[k]
            local[q] += 1
            n = b + sum(ell - 1 for s in a for ell in s)
            if best is None or (q, -n) > best[:2]:
                best = (q, -n, edges, a, d, atoms)
            if q > F(8, 3):
                print("CANDIDATE", b, edges, a, "chi_f", str(q), flush=True)
                weight_certificate(expand(b, edges, a), q)
                raise SystemExit
        hist.update(local)
        print("core", b, [(u, v, h[u][v]["m"]) for u, v in edges],
              "expansion_orbits", sum(local.values()), "max_chi_f", str(max(local)),
              "at_8/3", local[F(8, 3)], flush=True)
    print("TOTAL", b, "cores", ncores, "expansion_orbits", sum(hist.values()),
          "exact_chi_f_histogram", [(str(q), hist[q]) for q in sorted(hist)], flush=True)
    q, _, edges, a, d, atoms = best
    print("smallest_maximizer", b, list(zip(edges, a)), "chi_f", str(q),
          "branch_atom_denominator", d, "mask_numerators", atoms, flush=True)
    weight_certificate(expand(b, edges, a), q)
```
