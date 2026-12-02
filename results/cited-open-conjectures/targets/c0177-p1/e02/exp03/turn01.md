```python
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

# Test for a zero-cost self-loop of the column transfer. Such a loop
# can be repeated k times, so it decides every length if it exists.
lines = [t for t in combinations(range(1, 8), 3) if t[0] ^ t[1] ^ t[2] == 0]
deleted = (1, 2, 4)
points = {p: 63 + i for i, p in enumerate((3, 5, 6, 7))}
B = nx.Graph()
exposed = []
for l, triple in enumerate(lines):
    b = 9*l
    # Petersen minus a vertex: 6-cycle, with a terminal on each opposite pair.
    for i in range(6):
        B.add_edge(b+i, b+(i+1) % 6)
    for i, p in enumerate(triple):
        t = b+6+i
        B.add_edges_from([(t, b+i), (t, b+i+3)])
        if p in deleted:
            exposed.append((p, triple, t))
        else:
            B.add_edge(t, points[p])
ports = [t for _, _, t in sorted(exposed)]
dist = dict(nx.all_pairs_shortest_path_length(B))
port_sep = min(dist[u][v] for u, v in combinations(ports, 2))
assert len(B) == 67 and nx.is_connected(B) and len(ports) == 9 and port_sep >= 3

perm = [(4*j+1) % 9 for j in range(9)]
G = nx.disjoint_union_all([nx.empty_graph(67), nx.empty_graph(67)])
for b in (0, 67):
    G.add_edges_from((b+u, b+v) for u, v in B.edges())
G.add_edges_from((ports[j], 67+ports[perm[j]]) for j in range(9))
assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())

radii = (1, 1, 2, 3)
def var(v, c):
    return 4*v+c+1

gd = dict(nx.all_pairs_shortest_path_length(G))
cnf = []
for v in G:
    cnf.append([var(v, c) for c in range(4)])
    cnf.extend([-var(v, c), -var(v, e)] for c, e in combinations(range(4), 2))
    for w, d in gd[v].items():
        if w > v and d <= 3:
            cnf.extend([-var(v, c), -var(w, c)] for c, r in enumerate(radii) if d <= r)

print("lines:", lines, "ports:", ports, "minimum port separation:", port_sep)
with Solver(name="g4", bootstrap_with=cnf) as solver:
    # First try the 28-high lower bound: highs only on the 14 six-cycles,
    # each of which can contain at most one C and one D in the pole metric.
    cycle_only = [-var(b+v, c) for b in (0, 67) for v in range(67)
                  if v >= 63 or v % 9 >= 6 for c in (2, 3)]
    tight = solver.solve(assumptions=cycle_only)
    print("zero-hole self-loop with highs only on pole cycles:", tight)
    sat = tight or solver.solve()
    print("zero-hole self-loop without a high-count restriction:", sat)
    if sat:
        model = set(solver.get_model())
        col = [next(c for c in range(4) if var(v, c) in model) for v in range(134)]

if sat:
    def signature(b, t):
        return ("ABCD"[col[b+t]], *(
            min([radii[c]] + [dist[t][v] for v in B if col[b+v] == c])
            for c in (2, 3)))

    for b, label in ((0, "U"), (67, "V")):
        print(label, "".join("ABCD"[c] for c in col[b:b+67]))
    for c, r in enumerate(radii):
        vs = [v for v in G if col[v] == c]
        nearest = min((gd[v][w] for v, w in combinations(vs, 2)), default=float("inf"))
        assert nearest > r
        print("ABCD"[c], "count:", len(vs), "minimum distance:", nearest)
    for j in range(9):
        x, y = signature(0, ports[j]), signature(67, ports[perm[j]])
        assert not (x[0] == y[0] and x[0] in "AB")
        assert x[1]+y[1] >= 2 and x[2]+y[2] >= 3
        print("internal" if j < 6 else "closing", j, perm[j], x, y)
    print("outgoing self-loop state:", tuple(signature(0, ports[j]) for j in (6, 7, 8)))
    print("T[s,s] = 0; nonnegative costs imply mu = 0 and q_k = 0 for every k >= 2.")
```
