```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

# D consists only of length-1 edges. Sample its connected components
# independently: every cross-component overlap is 9/64, between 1/8 and 1/4.
# Thus we can certify whole families of cores by testing their direct components.
def canonical(adj):
    n = len(adj)
    cells = [tuple(i for i, a in enumerate(adj) if a.bit_count() == d)
             for d in range(4)]
    def rec(P):
        while True:
            masks = [sum(1 << i for i in C) for C in P]
            Q = []
            for C in P:
                groups = {}
                for i in C:
                    sig = tuple((adj[i] & m).bit_count() for m in masks)
                    groups.setdefault(sig, []).append(i)
                Q.extend(tuple(groups[k]) for k in sorted(groups))
            if len(Q) == len(P):
                break
            P = Q
        if len(P) == n:
            order = [C[0] for C in P]
            return tuple(sum(((adj[i] >> j) & 1) << t for t, j in enumerate(order))
                         for i in order)
        k = min((i for i in range(len(P)) if len(P[i]) > 1),
                key=lambda i: len(P[i]))
        C = P[k]
        return min(rec(P[:k] + [(u,), tuple(v for v in C if v != u)] + P[k+1:])
                   for u in C)
    return rec([C for C in cells if C])

def graph(adj):
    h = nx.Graph()
    h.add_nodes_from(range(len(adj)))
    h.add_edges_from((u, v) for u, a in enumerate(adj)
                     for v in range(u) if (a >> v) & 1)
    return h

def grow(level):
    out = set()
    for adj in level:
        n = len(adj)
        avail = [i for i, a in enumerate(adj) if a.bit_count() < 3]
        for k in (1, 2, 3):
            for N in combinations(avail, k):
                m = sum(1 << i for i in N)
                if any(adj[i] & m for i in N):
                    continue
                new = list(adj) + [m]
                for i in N:
                    new[i] |= 1 << n
                out.add(canonical(new))
    # Every connected graph of order >=2 admits a connected vertex deletion.
    return sorted(a for a in out if nx.check_planarity(graph(a))[0])

def ints(vec):
    f = [Fraction(float(t)).limit_denominator(10**7) if t else Fraction(0)
         for t in vec]
    d = lcm(*(x.denominator for x in f))
    return np.array([int(x*d) for x in f], dtype=object), d

def witness(h, flags):
    g = h.copy()
    for u, v, ell in flags:
        j = len(g)
        path = [u, *range(j, j+ell-1), v]
        g.add_edges_from(zip(path, path[1:]))
    assert nx.check_planarity(g)[0] and max(dict(g.degree()).values()) <= 3
    assert not any(nx.triangles(g).values())
    sets = list(nx.find_cliques(nx.complement(g)))
    M = np.zeros((len(sets), len(g)), dtype=int)
    for i, I in enumerate(sets):
        M[i, I] = 1
    r = linprog(-np.ones(len(g)), A_ub=M, b_ub=np.ones(len(sets)), bounds=(0, None))
    assert r.success
    w, _ = ints(r.x)
    div = gcd(*w)
    w = [int(x)//div for x in w]
    A = max(sum(w[i] for i in I) for I in sets)
    W = sum(w)
    assert min(w) >= 0 and 8*A < 3*W
    print("STRICT WITNESS", sorted(tuple(sorted(e)) for e in g.edges()),
          "2-connected", nx.is_biconnected(g), "weights", w,
          "W", W, "A", A, "8A-3W", 8*A-3*W, flush=True)
    raise SystemExit

def certify(adj, stats):
    n = len(adj)
    h = graph(adj)
    cap = [3-a.bit_count() for a in adj]
    flags = [(u, v, ell) for u, v in combinations(range(n), 2)
             if cap[u] and cap[v] and not h.has_edge(u, v) for ell in (2, 3)]
    # Direct endpoints can have additional length-3 paths, but their overlap
    # is already zero. A parallel length-2 path would create a triangle.
    indep = [s for s in range(1 << n)
             if all(not (s >> u & 1) or not (s & adj[u]) for u in range(n))]
    V = np.array([[(s >> u) & 1 for s in indep] for u in range(n)], dtype=int)
    N = len(indep)
    E = np.vstack((np.r_[np.ones(N, dtype=int), 0],
                   np.column_stack((V, -np.ones(n, dtype=int)))))
    rhs = np.r_[1, np.zeros(n, dtype=int)]
    c = np.r_[np.zeros(N, dtype=int), -1]
    rows = [np.r_[-V[u]*V[v], 3] if ell == 2 else np.r_[V[u]*V[v], 2]
            for u, v, ell in flags]
    bound = np.r_[np.zeros(N, dtype=int), 2]
    allflags = frozenset(range(len(flags)))
    inc = [{i for i, (u, v, _) in enumerate(flags) if k in (u, v)} for k in range(n)]
    stack = [(frozenset(), allflags)]
    split = False
    while stack:
        forced, allowed = stack.pop()
        assert forced <= allowed
        if any(len(forced & I) > k for I, k in zip(inc, cap)):
            continue
        fixed_graph = h.copy()
        fixed_graph.add_edges_from(flags[i][:2] for i in forced)
        if not nx.check_planarity(fixed_graph)[0]:
            continue
        for I, k in zip(inc, cap):
            if len(forced & I) == k:
                allowed = allowed - (I - forced)
        order = sorted(allowed)
        U = np.vstack([bound] + [rows[i] for i in order])
        r = linprog(c, A_ub=U, b_ub=np.ones(len(U)), A_eq=E, b_eq=rhs,
                    bounds=(0, None), method="highs-ds")
        assert r.success, r.message
        stats["LPs"] += 1
        x, d = ints(r.x)
        assert min(x) >= 0 and np.all(E @ x == rhs*d) and max(U @ x) <= d
        if 8*x[-1] >= 3*d:
            # Thin by mixing with the empty outcome to certify exactly 3/8.
            den = 8*x[-1]
            fixed = 3*x
            fixed[0] += den-3*d
            assert min(fixed) >= 0 and 8*fixed[-1] == 3*den
            assert np.all(E @ fixed == rhs*den) and max(U @ fixed) <= den
            stats["feasible_boxes"] += 1
            continue
        yz, e = ints(np.r_[r.ineqlin.marginals, r.eqlin.marginals])
        y, z = yz[:len(U)], yz[len(U):]
        assert max(y) <= 0 and np.all(U.T @ y + E.T @ z <= c*e)
        assert (sum(y)+z[0])*d == -x[-1]*e
        K = {i for i, yi in zip(order, y[1:]) if yi}
        # Only nonzero dual rows are needed for infeasibility. If these
        # paths fit into the graph class, reconstruct the strict weight witness.
        conflict = None
        for I, k in zip(inc, cap):
            if len(K & I) > k:
                conflict = sorted(K & I, key=lambda i: (i not in forced, i))[:k+1]
                break
        if conflict is None:
            test = h.copy()
            test.add_edges_from(flags[i][:2] for i in K)
            if nx.check_planarity(test)[0]:
                witness(h, [flags[i] for i in sorted(K)])
            conflict = sorted(K)
        # No valid assignment contains every conflict flag. Partition by its
        # first omitted flag; each surviving box retains an exact LP certificate.
        free = [i for i in conflict if i not in forced]
        assert free
        for i in free:
            stack.append((forced, allowed - {i}))
            forced = forced | {i}
        split = True
        stats["splits"] += 1
    stats["components_needing_split"] += int(split)

level = [(0,)]
total = Counter()
for n in range(1, 11):
    if n > 1:
        level = grow(level)
    stats = Counter()
    for adj in level:
        certify(adj, stats)
    stats["direct_components"] = len(level)
    total.update(stats)
    print("certified direct-component order", n, dict(stats), flush=True)
print("COMPLETE: arbitrary branch count with every direct component of order <=10",
      dict(total), flush=True)
```
