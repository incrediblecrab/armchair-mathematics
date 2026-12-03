```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

def audit(cycles, M, first, control=False):
    C = [c[i:] + c[:i] for c, i in zip(cycles, (0, 0))]
    E = [(v, c[(i+1) % len(c)]) for c in C for i, v in enumerate(c)] + M
    G = nx.Graph(E)
    assert len(E) == G.number_of_edges() and all(d == 3 for _, d in G.degree())
    L = nx.relabel_nodes(nx.line_graph(G),
                         {e: next(i for i, f in enumerate(E) if set(e) == set(f))
                          for e in nx.line_graph(G)})
    D = dict(nx.all_pairs_shortest_path_length(L))
    square = nx.power(L, 2)
    joins = [(u, v) for u, v in M if u in C[0] and v in C[1]]
    pairs = [(u, v) for i, (u, _) in enumerate(joins)
             for j, (_, v) in enumerate(joins) if i != j]
    assert first in pairs
    pairs = [first] + [p for p in pairs if p != first]
    hist = Counter()
    for a, b in pairs:
        ordinary = set()
        offset = 0
        for c, defect in zip(C, (a, b)):
            ordinary.update(offset + (c.index(defect) + t) % len(c)
                            for t in range(1, len(c), 2))
            offset += len(c)
        R = sorted(set(range(offset)) - ordinary)
        H = square.subgraph(R).copy()
        n = len(R)
        assert all(H.has_edge(i, j) == (D[i][j] <= 2) for i, j in combinations(R, 2))
        cores = {}
        for v in R:
            K = H.copy()
            K.remove_node(v)
            cores[v] = sorted(nx.k_core(K, k=4))
        with Solver() as s:
            var = lambda e, k: 4 * e + k + 1
            for e in R:
                s.add_clause([var(e, k) for k in range(4)])
            for e, f in H.edges():
                for k in range(4):
                    s.add_clause([-var(e, k), -var(f, k)])
            sat = s.solve()
            if sat:
                pos = set(x for x in s.get_model() if x > 0)
                color = [0 if i >= offset else 1 if i in ordinary else
                         2 + next(k for k in range(4) if var(i, k) in pos)
                         for i in range(len(E))]
                minima = tuple(min((D[i][j] for i, j in combinations(range(len(E)), 2)
                                    if color[i] == color[j] == k), default=float("inf"))
                               for k in range(6))
                assert all(d >= (2 if k < 2 else 3) for k, d in enumerate(minima))
        twice = 2 * H.number_of_edges()
        key = (twice, sum(bool(x) for x in cores.values()), sat)
        hist[key] += 1
        print("defects", (a,b), "2m/bound", (twice,4*n+2),
              "nonempty H-v cores", {v:x for v,x in cores.items() if x},
              "4col", sat)
        if (a,b) == first:
            print("R in cycle-position order:", [(i,E[i]) for i in R])
            print("H adjacency:", {i:sorted(H[i]) for i in R})
        if sat:
            print("cycle word (given cycle order), M=0:", "".join(map(str,color[:offset])),
                  "class minimum line-distances:", minima)
        if control and (a,b) == first:
            break
    print("hist (2m, surviving deletions, 4col):", sorted(hist.items()))

A = list(range(7))
B = [7,8,16,17,9,10,11,12,13,14,15]
M = [(0,7),(1,12),(2,5),(3,6),(4,8),(9,13),(10,16),(14,17),(11,15)]
print("Stretched 7+11:")
audit([A,B], M, (4,12))
print("Unstretched 7+9 negative control for the prescribed coloring:")
audit([A,list(range(7,16))],
      [(0,7),(1,12),(2,5),(3,6),(4,8),(9,13),(10,14),(11,15)], (4,12), True)
```
