```python
from itertools import combinations, product
import networkx as nx
import numpy as np
from pysat.solvers import Solver

S = (1, 1, 2, 3)
p, q = "12", "34"
profiles = list(product(*(range(r + 1) for r in S)))
idx = {h: i for i, h in enumerate(profiles)}
J = np.array([[all(a + 1 + b > r for a, b, r in zip(h, g, S))
               for g in profiles] for h in profiles], dtype=np.uint8)

def block(site):
    V = ["".join(v) for v in combinations("12345", 2)]
    G = nx.Graph()
    G.add_edges_from((u, v) for u, v in combinations(V, 2) if set(u).isdisjoint(v))
    G.remove_edge(p, q)
    if site:
        neighbors = sorted(G[site])
        G.remove_node(site)
        corners = [site + ":" + u for u in neighbors]
        G.add_edges_from(combinations(corners, 2))
        G.add_edges_from(zip(corners, neighbors))
    assert nx.is_connected(G)
    assert all(G.degree(v) == (2 if v in (p, q) else 3) for v in G)
    return G

def relation(G):
    V = sorted(G)
    D = dict(nx.all_pairs_shortest_path_length(G))
    assert D[p][q] >= 4
    near = [[tuple(i for i, w in enumerate(V) if 0 < D[v][w] <= r)
             for r in S] for v in V]
    counts = np.zeros((48, 48), dtype=np.int64)
    colors = [-1] * len(V)

    def profile(t):
        h = list(S)
        for v, c in zip(V, colors):
            h[c] = min(h[c], D[t][v])
        return idx[tuple(h)]

    def visit(todo, domains):
        if not todo:
            counts[profile(p), profile(q)] += 1
            return
        i = min(todo, key=lambda k: domains[k].bit_count())
        rest = todo - {i}
        for c in range(4):
            bit = 1 << c
            if domains[i] & bit:
                nxt = domains.copy()
                for k in near[i][c]:
                    nxt[k] &= ~bit
                if all(nxt[k] for k in rest):
                    colors[i] = c
                    visit(rest, nxt)
        colors[i] = -1

    visit(set(range(len(V))), [15] * len(V))
    print("order", len(V), "terminal distance", D[p][q],
          "local colourings", int(counts.sum()), "profile pairs", np.count_nonzero(counts))
    return (counts != 0).astype(np.uint8)

def mul(A, B):
    # Both factors are 0/1; each dot product is at most 48.
    return ((A @ B) != 0).astype(np.uint8)

def powers(A):
    seen, out = {}, []
    M = A
    while M.tobytes() not in seen:
        seen[M.tobytes()] = len(out) + 1
        out.append(M)
        M = mul(M, A)
    print("power", len(out) + 1, "equals power", seen[M.tobytes()],
          "; support sizes", [int(x.sum()) for x in out])
    return out

def ring(site, m, n):
    G = nx.Graph()
    k = m + n
    for i in range(k):
        H = block(None if i < m else site)
        G.add_edges_from(((i, u), (i, v)) for u, v in H.edges())
    G.add_edges_from(((i, q), ((i + 1) % k, p)) for i in range(k))
    assert len(G) == 10*m + 12*n and nx.is_connected(G) and set(dict(G.degree()).values()) == {3}
    return G

def direct_sat(G):
    V = sorted(G)
    D = dict(nx.all_pairs_shortest_path_length(G))
    ids = {v: [4*i+c+1 for c in range(4)] for i, v in enumerate(V)}
    clauses = []
    for v in V:
        clauses.append(ids[v])
        clauses.extend([-a, -b] for a, b in combinations(ids[v], 2))
    for u, v in combinations(V, 2):
        for c, r in enumerate(S):
            if D[u][v] <= r:
                clauses.append([-ids[u][c], -ids[v][c]])
    with Solver(name="g3", bootstrap_with=clauses) as solver:
        sat = solver.solve()
        if sat:
            model = set(solver.get_model())
            classes = [[v for v in V if ids[v][c] in model] for c in range(4)]
            assert sum(map(len, classes)) == len(V)
            assert all(D[u][v] > r for C, r in zip(classes, S) for u, v in combinations(C, 2))
    return sat, 4*len(V), len(clauses)

print("B")
FB = relation(block(None))
BP = powers(mul(FB, J))
for site in ("35", "13"):
    print("\nT at", site)
    FT = relation(block(site))
    TP = powers(mul(FT, J))
    diag = [[int(np.trace(mul(A, B))) for B in TP] for A in BP]
    print("positive diagonal counts: rows m=1,...; columns n=1,...")
    for row in diag:
        print(row)
    zeros = [(m, n) for m, row in enumerate(diag, 1)
             for n, val in enumerate(row, 1) if not val]
    print("zero representatives", zeros)
    checks = {(1, 1)}
    if zeros:
        checks.add(min(zeros, key=lambda mn: 10*mn[0] + 12*mn[1]))
        for name, F in (("B", FB), (site, FT)):
            print("F sparse rows (lexicographic profile index, hex column mask)", name,
                  [(i, hex(sum(1 << int(j) for j in np.flatnonzero(row))))
                   for i, row in enumerate(F) if row.any()])
    for m, n in sorted(checks):
        sat, variables, clauses = direct_sat(ring(site, m, n))
        assert sat == bool(diag[m-1][n-1])
        print("whole-ring check", (site, m, n), "SAT" if sat else "UNSAT",
              "variables", variables, "clauses", clauses)
```
