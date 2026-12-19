```python
from itertools import combinations

import networkx as nx
import sympy as sp


def main():
    graph = nx.Graph()
    graph.add_node("z")
    for i in (1, 2):
        layer = [(i, j) for j in range(1, 17)]
        graph.add_nodes_from(layer)
        for u, v in combinations(layer, 2):
            if (u, v) != ((i, 1), (i, 2)):
                graph.add_edge(u, v)
        graph.add_edge("z", (i, 1))

    vertices = list(graph)
    n = len(vertices)
    simple = not graph.is_multigraph() and nx.number_of_selfloops(graph) == 0
    undirected = not graph.is_directed()
    connected = nx.is_connected(graph)
    print(f"n = {n}, m = {graph.number_of_edges()}, n >= 2: {n >= 2}")
    print(f"simple: {simple}, undirected: {undirected}, connected: {connected}")
    if not (n >= 2 and simple and undirected and connected):
        print("VERDICT: DOES-NOT-REFUTE")
        return

    A = sp.Matrix([[int(graph.has_edge(u, v)) for v in vertices] for u in vertices])
    D = sp.diag(*(graph.degree[v] for v in vertices))
    L = D - A
    x = sp.Symbol("x")
    p = A.charpoly(x).as_expr()
    q = L.charpoly(x).as_expr()
    print("rank(A) =", A.rank())
    print("det(xI - A) =", sp.factor(p))
    print("det(xI - L) =", sp.factor(q))

    # Joint isolation gives every distinct real root one index in increasing
    # order, even when polynomials share it. The roots of p(x-2) are lambda_i+2;
    # the polynomial x marks zero for the check on mu_n.
    roots = sp.intervals([p.subs(x, x - 2), q, x], eps=sp.Rational(1, 100000))

    def root_indices(poly_index):
        return [
            k
            for k, (_, multiplicities) in enumerate(roots)
            for _ in range(multiplicities.get(poly_index, 0))
        ]

    adj, lap, zero = map(root_indices, range(3))
    if (len(adj), len(lap), len(zero)) != (n, n, 1):
        print("VERDICT: UNDECIDED (real-root counts do not match polynomial degrees)")
        return

    def bounds(index, shift=0):
        lo, hi = roots[index][0]
        return lo + shift, hi + shift

    mu_n_is_zero = lap[0] == zero[0]
    violates = adj[-2] > lap[-1]
    print("mu_n = 0:", mu_n_is_zero)
    print("lambda_2 bounds:", bounds(adj[-2], -2))
    print("mu_1 bounds:", bounds(lap[-1]))
    print("mu_1 - 2 bounds:", bounds(lap[-1], -2))
    print("lambda_2 > mu_1 - 2:", violates)
    print("VERDICT: REFUTES" if mu_n_is_zero and violates else "VERDICT: DOES-NOT-REFUTE")


if __name__ == "__main__":
    main()
```
