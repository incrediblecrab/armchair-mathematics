```python
from collections import Counter, defaultdict
from itertools import combinations
from math import lcm
import networkx as nx
import numpy as np
import sympy as sp
from pysat.solvers import Solver
from scipy.optimize import linprog

# Merge the completed kernel census with an independent bridge census.
# If A,B are the sides of a bridge and alpha(A)+alpha(B)>k=3n/8,
# the sum must be k+1 and both endpoints must be forced on their sides.
# HT06 on each side minus its endpoint then gives
# alpha(A)+alpha(B) >= 2+3(n-2)/8 = k+5/4, impossible.
# Thus both sides are tight. In maximum degree three every cut vertex
# is incident to a bridge, so this accounts for all non-biconnected cases.
H = nx.cycle_graph(8)
H.add_edges_from([(0, 4), (1, 5)])
seeds = {
    8: [H],
    16: [nx.from_graph6_bytes(s.encode()) for s in (
        "Ohc__OE@OE?C?D?A_?_?B",
        "Ohc__OE@OE?C?D?B??O?B",
        "Ohcg_KA?W@?A?B?B??O?B",
        "Ohd@?_K@?E?Q?W?C_@G?H",
        "OheA@COA?K?a?W?K?@O?J",
    )],
    24: [nx.from_graph6_bytes(s.encode()) for s in (
        "Whe?GT?@H??DC??A_G??D?_???g?_O?G???B??OO??__??d",
        "WlOWGS@?GC_D?C?@_?G?D??C??G?@G??U???G??G??G???H",
        "WlOWGS@?GC_@?@?G_A??H??W?A???O??m???G??G??G???P",
        "WlOWGS@?GC_@?@?G_A??H??W?A???W??i???G??G??C???H",
        "W[Ci?cEA?@_G?@?C_@??H??W?A???O??m???O??G??G???P",
        "W[Ci?cEA?@_G?@?C_@??H??W?A???W??e???O??G??G???H",
        "WkCi?cEA?@_G?@?C_@??H??W?A???O??m???G??G??G???P",
        "WkCi?cEA?@_G?@?C_@??H??W?A???W??i???G??G??C???H",
        "WlOWGC@AG?_@?H?O??GC@??S?IC??@??C?C???@G?@???@@",
    )],
}
catalog = defaultdict(list)

def add(n, G):
    assert set(G) == set(range(n))
    if not any(nx.is_isomorphic(G, Q) for Q in catalog[n]):
        catalog[n].append(G)

def witness(G, M):
    n = len(G)
    # The unrestricted feasibility tests already succeeded. Try to compress
    # their certificates to eight equiprobable atoms for the final report.
    def var(v, c):
        return 1 + 8*v + c
    with Solver(name="g4") as sat:
        for v in G:
            for C in combinations(range(8), 6):
                sat.add_clause([var(v, c) for c in C])
        for u, v in G.edges():
            for c in range(8):
                sat.add_clause([-var(u, c), -var(v, c)])
        u, v = next(iter(G.edges()))
        for c in range(8):
            sat.add_clause([var(u, c) if c < 3 else -var(u, c)])
            sat.add_clause([var(v, c) if 3 <= c < 6 else -var(v, c)])
        sat.conf_budget(60000)
        if sat.solve_limited():
            on = set(sat.get_model())
            masks = [sum(1 << v for v in G if var(v, c) in on) for c in range(8)]
            return 8, sorted(Counter(masks).items())

    # Failure to compress is not evidence against convex-hull membership.
    M = sorted(M)
    A = np.array([[1]*len(M)] + [[(s >> v) & 1 for s in M] for v in range(n)])
    b = [8] + [3]*n
    res = linprog(np.zeros(len(M)), A_eq=A, b_eq=b, bounds=(0, None), method="highs-ds")
    assert res.success, res.message
    J = np.flatnonzero(res.x > 0)
    B = sp.Matrix(A[:, J].tolist())
    x, free = B.gauss_jordan_solve(sp.Matrix(b))
    assert not free.rows and B*x == sp.Matrix(b) and all(t >= 0 for t in x)
    D = lcm(*(int((t/8).q) for t in x))
    return D, [(M[int(j)], int(D*t/8)) for j, t in zip(J, x) if t]

for n in (8, 16, 24):
    for G in seeds[n]:
        assert nx.is_biconnected(G)
        add(n, G)
    if n > 8:
        for R in catalog[n-8]:
            for u in H:
                if H.degree(u) != 2:
                    continue
                for v in R:
                    if R.degree(v) != 2:
                        continue
                    G = nx.disjoint_union(H, R)
                    G.add_edge(u, 8+v)
                    add(n, G)

hist = Counter()
for n, graphs in sorted(catalog.items()):
    for G in graphs:
        assert nx.is_connected(G) and nx.number_of_selfloops(G) == 0
        planar, embedding = nx.check_planarity(G)
        assert planar and not any(nx.triangles(G).values())
        embedding.check_structure()
        assert max(dict(G.degree()).values()) <= 3
        maximal = list(nx.find_cliques(nx.complement(G)))
        k = max(map(len, maximal))
        assert 8*k == 3*n
        M = {sum(1 << v for v in s) for s in maximal if len(s) == k}
        D, atoms = witness(G, M)
        assert all(s in M and a > 0 for s, a in atoms)
        assert sum(a for s, a in atoms) == D
        assert all(8*sum(a for s, a in atoms if s >> v & 1) == 3*D for v in G)
        bridges = len(list(nx.bridges(G)))
        hist[n, bridges, D] += 1
        code = nx.to_graph6_bytes(G, header=False).decode().strip()
        print("graph6", code, "edges", G.number_of_edges(), "bridges", bridges,
              "alpha", k, "#maximum", len(M), "D", D, "hex_mask:numerator",
              " ".join(f"{s:x}:{a}" for s, a in atoms), flush=True)
print("certified counts by (order, number of bridges, certificate denominator):",
      sorted(hist.items()))
```
