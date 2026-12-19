```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import gcd, lcm
from time import monotonic

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog
from scipy.sparse import block_diag, bmat, csc_matrix, hstack

start = monotonic()
target = Fraction(8, 3)
seeds = [
    nx.from_graph6_bytes(s) for s in (
        b"OUOh?cH@?C_D_?O?_A??H",
        b"OUOh?cH@?C_E_?O?_@??H",
        b"OcP`_oG@GC?H?H?ES???E",
    )
] + [nx.dodecahedral_graph()]

def edits(g):
    yield g
    for v in sorted(g):
        h = g.copy()
        h.remove_node(v)
        yield h
    for u, v in sorted(tuple(sorted(e)) for e in g.edges):
        h = g.copy()
        h.remove_edge(u, v)
        yield h
        for k in (1, 2):
            h = g.copy()
            h.remove_edge(u, v)
            nx.add_path(h, [u, *range(len(g), len(g) + k), v])
            yield h

def cofacial_triples(g, emb):
    seen, ans = set(), set()
    for u in emb:
        for v in emb[u]:
            if (u, v) not in seen:
                face = emb.traverse_face(u, v, seen)
                ports = sorted(x for x in set(face) if g.degree(x) == 2)
                ans.update(combinations(ports, 3))
    return sorted(ans)

def labeled(g, ports):
    order = list(ports) + sorted(set(g) - set(ports))
    idx = {v: i for i, v in enumerate(order)}
    h = nx.Graph()
    h.add_nodes_from(range(len(g)))
    h.add_edges_from((idx[u], idx[v]) for u, v in g.edges)
    nx.set_node_attributes(h, {v: int(v < 3) for v in h}, "port")
    return h

def coloring83(g):
    def var(v, c):
        return 8*v + c + 1
    with Solver(name="g4") as s:
        for v in g:
            # At least three of eight: no six can all be absent.
            for cs in combinations(range(8), 6):
                s.add_clause([var(v, c) for c in cs])
        for u, v in g.edges:
            for c in range(8):
                s.add_clause([-var(u, c), -var(v, c)])
        u, v = next(iter(g.edges))
        for x, cs in ((u, range(3)), (v, range(3, 6))):
            for c in range(8):
                s.add_clause([var(x, c) if c in cs else -var(x, c)])
        s.conf_budget(30000)
        if s.solve_limited() is not True:
            return False
        pos = set(k for k in s.get_model() if k > 0)
        triples = [set([c for c in range(8) if var(x, c) in pos][:3]) for x in g]
        assert all(len(a) == 3 for a in triples)
        assert all(not triples[x] & triples[y] for x, y in g.edges)
        return True

def key6(g):
    return nx.to_graph6_bytes(g, header=False).strip().decode()

library = []
sat_skips = 0
for si, seed in enumerate(seeds):
    groups = {a: [] for a in range(3)}
    for g in edits(seed):
        if min(dict(g.degree()).values()) < 2 or not nx.is_biconnected(g):
            continue
        planar, emb = nx.check_planarity(g)
        assert planar and not any(nx.triangles(g).values())
        ts = cofacial_triples(g, emb)
        if not ts:
            continue
        maximal = [set(c) for c in nx.find_cliques(nx.complement(g))]
        alpha = max(map(len, maximal))
        maxima = [c for c in maximal if len(c) == alpha]
        for t in ts:
            a = g.subgraph(t).number_of_edges()
            patterns = {tuple(v in c for v in t) for c in maxima}
            rank = (8*alpha - 3*len(g), len(patterns), len(maxima), -len(g))
            groups[a].append((rank, g, t))
    for a, candidates in groups.items():
        taken = 0
        for _, g, t in sorted(candidates, key=lambda x: x[0]):
            h = labeled(g, t)
            if any(len(h) == len(k) and nx.is_isomorphic(
                    h, k, node_match=lambda x, y: x["port"] == y["port"])
                   for _, _, k in library):
                continue
            if not coloring83(h):
                sat_skips += 1
                continue
            library.append((si, a, h))
            taken += 1
            if taken == 2:
                break

def local(g):
    sets, masks = [], []
    for m in range(8):
        t = [i for i in range(3) if m >> i & 1]
        if g.subgraph(t).number_of_edges():
            continue
        free = set(range(3, len(g))) - {y for x in t for y in g[x]}
        completions = nx.find_cliques(nx.complement(g.subgraph(free))) if free else [()]
        for c in completions:
            I = tuple(t) + tuple(c)
            assert all(not g.has_edge(u, v) for u, v in combinations(I, 2))
            sets.append(I)
            masks.append(m)
    # Within each exact mask only maximal interior completions are needed:
    # extending an interior set preserves the mask and only helps marginals.
    n, k = len(g), len(sets)
    inc = csc_matrix(([1]*sum(map(len, sets)),
                      ([v for I in sets for v in I],
                       [i for i, I in enumerate(sets) for v in I])), shape=(n, k))
    maskmat = csc_matrix((np.ones(k), (masks, range(k))), shape=(8, k))
    return sets, masks, inc, maskmat

def integer_support(x, limit=10**6):
    q = [(int(i), Fraction(float(x[i])).limit_denominator(limit))
         for i in np.flatnonzero(x > 0)]
    d = lcm(*(r.denominator for _, r in q))
    return [(i, r.numerator*(d//r.denominator)) for i, r in q if r]

def integer_weights(x):
    w = [0]*len(x)
    for i, k in integer_support(x):
        w[i] = k
    d = gcd(*w)
    assert d > 0
    return [k//d for k in w]

def mask_opt(data, w):
    best = [None]*8
    for I, m in zip(data[0], data[1]):
        z = sum(w[v] for v in I)
        if best[m] is None or z > best[m]:
            best[m] = z
    return best

def joint_upper(x, L, R, pairs, n, k):
    mass = [0]*16
    cover = [0]*(n+k)
    total = 0
    a, b = len(L[0]), len(R[0])
    for j, z in integer_support(x):
        if j < a:
            mass[L[1][j]] += z
            for v in L[0][j]:
                cover[v] += z
        elif j < a+b:
            j -= a
            mass[8+R[1][j]] += z
            for v in R[0][j]:
                cover[n+v] += z
        else:
            s, t = pairs[j-a-b]
            mass[s] -= z
            mass[8+t] -= z
            total += z
    if any(mass) or min(cover) <= 0:
        return None
    return Fraction(total, min(cover))

perms = list(permutations(range(3)))
couplings = []
for p in perms:
    # Left terminal i joins right terminal p[i].
    pairs = [(s, t) for s in range(8) for t in range(8)
             if not any((s >> i & 1) and (t >> p[i] & 1) for i in range(3))]
    assert len(pairs) == 27
    mat = csc_matrix((-np.ones(54),
                     ([r for s, t in pairs for r in (s, 8+t)],
                      np.repeat(np.arange(27), 2))), shape=(16, 27))
    couplings.append((p, pairs, mat))

data = [local(g) for _, _, g in library]
branch = [sum(d == 3 for _, d in g.degree()) + 3 for _, _, g in library]
side_chi = []
for i, ((si, a, g), d) in enumerate(zip(library, data)):
    res = linprog(np.ones(len(d[0])), A_ub=-d[2], b_ub=-np.ones(len(g)),
                  method="highs-ds")
    assert res.success, res.message
    w = integer_weights(-res.ineqlin.marginals)
    lo = Fraction(sum(w), max(z for z in mask_opt(d, w) if z is not None))
    cover = [0]*len(g)
    total = 0
    for j, z in integer_support(res.x):
        total += z
        for v in d[0][j]:
            cover[v] += z
    hi = Fraction(total, min(cover))
    assert lo == hi
    side_chi.append(lo)
    print("piece", i, "seed", si, "terminal edges", a, "graph6", repr(key6(g)),
          "terminals 0,1,2; branch contribution", branch[i], "chi", str(lo))
print("SAT skips (not conclusions):", sat_skips, flush=True)

jobs = sorted(combinations(range(len(library)), 2),
              key=lambda ij: (library[ij[0]][1] == library[ij[1]][1],
                              -(branch[ij[0]] + branch[ij[1]])))
jobs += [(i, i) for i in range(len(library))]
stats, values, unresolved = Counter(), Counter(), []
largest_gain = None
for i, j in jobs:
    if monotonic() - start > 240:
        break
    L, R = data[i], data[j]
    g, h = library[i][2], library[j][2]
    n, k = len(g), len(h)
    nv = len(L[0]) + len(R[0])
    ub = hstack([-block_diag((L[2], R[2])), csc_matrix((n+k, 27))], format="csc")
    eq0 = block_diag((L[3], R[3]), format="csc")
    for p, pairs, cm in couplings:
        sol = linprog(np.r_[np.zeros(nv), np.ones(27)],
                      A_ub=ub, b_ub=-np.ones(n+k),
                      A_eq=hstack([eq0, cm], format="csc"), b_eq=np.zeros(16),
                      method="highs-ds")
        assert sol.success, sol.message
        w = integer_weights(-sol.ineqlin.marginals)
        a, b = mask_opt(L, w[:n]), mask_opt(R, w[n:])
        A = max(a[s]+b[t] for s, t in pairs if a[s] is not None and b[t] is not None)
        W = sum(w)
        lo = Fraction(W, A)
        hi = joint_upper(sol.x, L, R, pairs, n, k)
        stats["solved"] += 1
        if 8*A < 3*W:
            H = nx.disjoint_union(g, h)
            H.add_edges_from((v, n+p[v]) for v in range(3))
            assert nx.check_planarity(H)[0] and max(dict(H.degree()).values()) == 3
            assert not any(nx.triangles(H).values()) and nx.number_of_selfloops(H) == 0
            print("COUNTEREXAMPLE:", i, j, p, "edges", sorted(H.edges()),
                  "weights", w, "left/right exact-mask maxima", a, b,
                  "A,W,3W-8A", A, W, 3*W-8*A, flush=True)
            raise SystemExit
        if hi is None or hi > target:
            unresolved.append((i, j, p, str(lo), str(hi)))
            continue
        assert lo <= hi
        stats["exactly certified at 8/3 or better"] += 1
        stats["certified beyond 20 branch vertices"] += int(branch[i]+branch[j] > 20)
        stats["certified with adjacent terminals"] += int(bool(library[i][1] or library[j][1]))
        if lo == hi:
            stats["exact optimum"] += 1
            values[str(lo)] += 1
            gain = lo - max(side_chi[i], side_chi[j])
            stats["strict increase over both sides"] += int(gain > 0)
            if largest_gain is None or gain > largest_gain[0]:
                largest_gain = (gain, i, j, p, lo, branch[i]+branch[j], w, a, b, W, A)

print("counts", dict(stats), "scheduled", 6*len(jobs))
print("exact joint chi histogram", dict(values))
print("greatest increase (gain, pieces, permutation, chi, branches, weights, mask optima, W,A)",
      largest_gain)
print("unresolved", len(unresolved), unresolved[:5], "elapsed", round(monotonic()-start, 1))
```
