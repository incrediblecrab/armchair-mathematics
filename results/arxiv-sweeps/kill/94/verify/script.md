```python
import json
from itertools import count

import networkx as nx
import sympy as sp


WITNESS = '{"n": 2, "vertices": [0, 1, 2, 3], "edges": [[0, 1], [0, 2], [0, 3]]}'


def charpoly(graph, vertices):
    size = len(vertices)
    matrix = sp.Matrix(size, size, lambda i, j: int(graph.has_edge(vertices[i], vertices[j])))
    return matrix.charpoly().as_poly()


def distance(left, right):
    return sp.expand(sum((a - b) ** 2 for a, b in zip(left, right)))


def root_bounds(poly, eps):
    # Rational isolating intervals, in descending order and with multiplicity.
    return [
        interval
        for interval, multiplicity in reversed(poly.intervals(eps=eps))
        for _ in range(multiplicity)
    ]


def distance_bounds(left, right):
    lower = upper = 0
    for (a, b), (c, d) in zip(left, right):
        lo, hi = a - d, b - c
        lower += 0 if lo <= 0 <= hi else min(lo**2, hi**2)
        upper += max(lo**2, hi**2)
    return lower, upper


def compare_distances(polys, gap):
    for k in count():
        eps = sp.Rational(1, 2 ** (k + 3))
        cp, witness, deletion = (root_bounds(p, eps) for p in polys)
        w_lo, w_hi = distance_bounds(cp, witness)
        e_lo, e_hi = distance_bounds(cp, deletion)
        if w_hi < e_lo:
            return -1
        if e_hi < w_lo:
            return 1
        if k == 0:
            # Unequal distances eventually separate; rule out an exact tie first.
            t = sp.Dummy("t")
            if sp.minimal_polynomial(gap, t) == t:
                return 0


def check(w):
    n, vertices = w["n"], w["vertices"]
    if type(n) is not int or n < 2 or len(vertices) != 2 * n or len(set(vertices)) != 2 * n:
        return False, "The witness does not specify a valid order and vertex set."

    h = nx.Graph()
    h.add_nodes_from(vertices)
    for edge in w["edges"]:
        if len(edge) != 2:
            return False, "A witness edge does not have two endpoints."
        u, v = edge
        if u not in h or v not in h or u == v or h.has_edge(u, v):
            return False, "The edge list does not specify a simple graph on the given vertices."
        h.add_edge(u, v)

    cp = nx.Graph()
    cp.add_nodes_from(vertices)
    cp.add_edges_from(
        (vertices[i], vertices[j])
        for i in range(2 * n)
        for j in range(i + 1, 2 * n)
        if i // 2 != j // 2
    )
    deletion = cp.copy()
    deletion.remove_edge(vertices[0], vertices[2])

    if nx.is_isomorphic(h, cp):
        return False, f"The witness is isomorphic to CP_{n} and is excluded."
    if nx.is_isomorphic(h, deletion):
        return False, "The witness is isomorphic to the conjectured minimizer."

    polys = [charpoly(g, vertices) for g in (cp, h, deletion)]
    cp_spectrum, h_spectrum, deletion_spectrum = (p.real_roots()[::-1] for p in polys)
    dh = distance(cp_spectrum, h_spectrum)
    de = distance(cp_spectrum, deletion_spectrum)
    comparison = compare_distances(polys, dh - de)

    if comparison < 0:
        return True, f"The eligible witness has distance {dh} to CP_{n}, strictly below the edge deletion's distance {de}."
    if comparison == 0:
        return True, f"The eligible witness ties the edge deletion at distance {de} without being isomorphic to it."
    return False, f"The witness distance {dh} exceeds the edge deletion's distance {de}."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
