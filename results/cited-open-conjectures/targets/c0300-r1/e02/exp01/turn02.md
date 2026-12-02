```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod

import networkx as nx
import numpy as np
from scipy.optimize import linprog

b = 8
cutoff = Fraction(5, 2)
target = Fraction(8, 3)

def partitions(n, lo=2):
    if n == 0:
        yield ()
    for k in range(lo, n + 1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def pairings(v):
    if not v:
        yield ()
    else:
        for i in range(1, len(v)):
            for rest in pairings(v[1:i] + v[i+1:]):
                yield ((v[0], v[i]),) + rest

def add(g, u, v):
    if g.has_edge(u, v):
        g[u][v]["m"] += 1
    else:
        g.add_edge(u, v, m=1)

em = nx.isomorphism.categorical_edge_match("m", 1)

def all_cores(n):
    # Petersen's theorem: a bridgeless cubic multigraph has a perfect
    # matching. Its complement consists of cycles, including possible digons.
    buckets = defaultdict(list)
    for parts in partitions(n):
        base = nx.Graph()
        s = 0
        for k in parts:
            for i in range(k):
                add(base, s+i, s+(i+1) % k)
            s += k
        for M in pairings(tuple(range(n))):
            g = base.copy()
            for u, v in M:
                add(g, u, v)
            if not nx.is_biconnected(g) or not nx.check_planarity(g)[0]:
                continue
            key = (len(g.edges), sum(nx.triangles(g).values()))
            if any(nx.is_isomorphic(g, h, edge_match=em) for h in buckets[key]):
                continue
            assert all(sum(a["m"] for a in g[v].values()) == 3 for v in g)
            buckets[key].append(g)
            yield g

def ints(a):
    f = [Fraction(float(t)).limit_denominator(10**6) if t else Fraction(0) for t in a]
    d = lcm(*(x.denominator for x in f))
    return np.array([int(x*d) for x in f], dtype=object), d

def perm_cycles(p):
    rem = set(range(len(p)))
    out = []
    while rem:
        i = min(rem)
        cycle = []
        while i in rem:
            rem.remove(i)
            cycle.append(i)
            i = p[i]
        out.append(cycle)
    return out

def fixed_sum(dom, cycles):
    # Burnside numerator; each fixed assignment is constant on each cycle.
    return sum(prod(len(set.intersection(*(dom[i] for i in C))) for C in P) for P in cycles)

def expanded(edges, mult, choices):
    g = nx.Graph()
    g.add_nodes_from(range(b))
    n = b
    for (u, v), m, k in zip(edges, mult, choices):
        lengths = [1] + [3]*(m-1) if k == -1 else [2]*k + [3]*(m-k)
        for ell in lengths:
            path = [u, *range(n, n+ell-1), v]
            n += ell-1
            g.add_edges_from(zip(path, path[1:]))
    assert nx.is_biconnected(g) and nx.check_planarity(g)[0]
    assert not any(nx.triangles(g).values()) and max(dict(g.degree()).values()) == 3
    return g

def weights(g, q):
    maximal = list(nx.find_cliques(nx.complement(g)))
    M = np.zeros((len(maximal), len(g)), dtype=int)
    for i, I in enumerate(maximal):
        M[i, I] = 1
    r = linprog(-np.ones(len(g)), A_ub=M, b_ub=np.ones(len(M)), bounds=(0, None))
    assert r.success
    w, _ = ints(r.x)
    div = gcd(*w)
    w = [int(x)//div for x in w]
    A = max(sum(w[i] for i in I) for I in maximal)
    W = sum(w)
    assert min(w) >= 0 and Fraction(W, A) == q
    print("expanded_edges", sorted(tuple(sorted(e)) for e in g.edges()),
          "n", len(g), "alpha", max(map(len, maximal)), "w", w, "W", W, "A", A,
          "8A-3W", 8*A-3*W, flush=True)

total = Counter()
best = None
ncores = 0
for h in all_cores(b):
    ncores += 1
    edges = sorted(tuple(sorted(e)) for e in h.edges())
    m = [h[u][v]["m"] for u, v in edges]
    s = len(edges)
    idx = {e:i for i, e in enumerate(edges)}
    perms = sorted({
        tuple(idx[tuple(sorted((p[u], p[v])))] for u, v in edges)
        for p in nx.isomorphism.GraphMatcher(h, h, edge_match=em).isomorphisms_iter()
    })
    triangles = [sum(1 << idx[e] for e in combinations(t, 2))
                 for t in combinations(range(b), 3) if all(e in idx for e in combinations(t, 2))]
    V0 = np.array([[(mask >> i) & 1 for mask in range(1 << b)] for i in range(b)], dtype=int)
    B0 = np.array([V0[u]*V0[v] for u, v in edges])
    seen, hist = set(), Counter()
    solves = 0
    for D in range(1 << s):
        if D in seen or any(D & t == t for t in triangles):
            continue
        direct = [i for i in range(s) if (D >> i) & 1]
        images = [sum(1 << p[i] for i in direct) for p in perms]
        seen.update(images)
        stab = [perm_cycles(p) for p, im in zip(perms, images) if im == D]
        # -1: one direct path, all others length 3. Otherwise k is the
        # number of paths of length 2, and all other paths have length 3.
        initial = [{-1} if i in direct else set(range(m[i]+1)) for i in range(s)]
        keep = ~np.any(B0[direct, :], axis=0)
        B, V = B0[:, keep], V0[:, keep]
        N = V.shape[1]
        E = np.vstack((np.r_[np.ones(N, dtype=int), 0],
                       np.column_stack((V, -np.ones(b, dtype=int)))))
        rhs = np.r_[1, np.zeros(b, dtype=int)]
        c = np.r_[np.zeros(N, dtype=int), -1]
        numer = Counter()
        stack = [initial]
        while stack:
            dom = stack.pop()
            rows = [np.r_[np.zeros(N, dtype=int), 2]]
            # The master LP imposes the union of the inequalities of every
            # assignment in this box. A feasible master colors all of them.
            not_always_required = [None]
            for i, ks in enumerate(dom):
                if ks == {-1}:
                    continue
                if max(ks) > 0:
                    rows.append(np.r_[-B[i], 3])
                    not_always_required.append(i if min(ks) == 0 else None)
                if min(ks) < m[i]:
                    rows.append(np.r_[B[i], 2])
                    not_always_required.append(i if max(ks) == m[i] else None)
            U = np.array(rows)
            r = linprog(c, A_ub=U, b_ub=np.ones(len(U)), A_eq=E, b_eq=rhs,
                        bounds=(0, None), method="highs-ds")
            solves += 1
            assert r.success, r.message
            x, d = ints(r.x)
            yz, e = ints(np.r_[r.ineqlin.marginals, r.eqlin.marginals])
            y, z = yz[:len(U)], yz[len(U):]
            assert min(x) >= 0 and np.all(E @ x == rhs*d) and max(U @ x) <= d
            assert max(y) <= 0 and np.all(U.T @ y + E.T @ z <= c*e)
            assert (sum(y) + z[0])*d == -x[-1]*e
            q = Fraction(d, int(x[-1]))
            if q > cutoff:
                split = next((i for i, v in zip(not_always_required, y)
                              if i is not None and v != 0), None)
                if split is not None:
                    for k in sorted(dom[split]):
                        child = dom.copy()
                        child[split] = {k}
                        stack.append(child)
                    continue
                # Every nonzero dual row is now present in every assignment,
                # so the master optimum is exact for every one of them.
                choice = tuple(max(ks) for ks in dom)
                n = b + sum(2*(mi-1) if k == -1 else 2*mi-k for k, mi in zip(choice, m))
                if best is None or (q, -n) > best[:2]:
                    atoms = [(int(mask), int(w)) for mask, w in zip(np.flatnonzero(keep), x[:-1]) if w]
                    best = (q, -n, edges, m, choice, d, atoms)
                if q > target:
                    print("CANDIDATE", q, list(zip(edges, m, choice)), flush=True)
                    weights(expanded(edges, m, choice), q)
                    raise SystemExit
            numer[q if q > cutoff else cutoff] += fixed_sum(dom, stab)
        assert sum(numer.values()) == fixed_sum(initial, stab)
        for q, val in numer.items():
            assert val % len(stab) == 0
            hist[q] += val // len(stab)
    total.update(hist)
    print("core", ncores, "multiedges", list(zip(edges, m)), "LPs", solves,
          "orbits", sum(hist.values()), "strictly_above_5/2",
          [(str(q), hist[q]) for q in sorted(hist) if q > cutoff], flush=True)

print("TOTAL", b, "cores", ncores, "orbits", sum(total.values()), "at_most_5/2", total[cutoff],
      "strictly_above_5/2", [(str(q), total[q]) for q in sorted(total) if q > cutoff], flush=True)
if best:
    q, _, edges, mult, choice, d, atoms = best
    print("smallest_maximizer", q, list(zip(edges, mult, choice)),
          "branch_atom_denominator", d, "mask_numerators", atoms, flush=True)
    weights(expanded(edges, mult, choice), q)
```
