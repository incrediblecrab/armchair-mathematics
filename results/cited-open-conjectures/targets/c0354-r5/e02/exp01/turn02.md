```python
from itertools import combinations
from math import comb
import networkx as nx

def clique_vectors(s):
    coords = [(d-c, c) for d in range(s//2 + 1) for c in range(d+1)]
    types = []
    for u, c in coords:
        for W in range(1 << s):
            k = W.bit_count() + c - u  # set size minus p
            if 0 <= k <= s:
                a = tuple((W & ((1 << j)-1)).bit_count() - u for j in range(s+1))
                types.append((u, c, k, a))

    def compatible(A, B):
        need = max(0, A[2] + B[2] - s)
        return any(x + y - j >= need
                   for j, (x, y) in enumerate(zip(A[3], B[3])))

    nodes = [A for A in types if compatible(A, A)]
    G = nx.Graph()
    G.add_nodes_from(range(len(nodes)))
    G.add_edges_from((i, j) for i, j in combinations(G, 2)
                     if compatible(nodes[i], nodes[j]))
    vectors = set()
    count = 0
    for C in nx.find_cliques(G):
        count += 1
        v = [0] * len(coords)
        for i in C:
            v[coords.index(nodes[i][:2])] += 1
        vectors.add(tuple(v))
    return coords, vectors, count

def coefficients(f):
    # Newton basis: 1, x, y, binom(x,2), xy, binom(y,2).
    # All score polynomials have total degree at most two at these slacks.
    a, b, c = f(0, 0), f(1, 0), f(0, 1)
    return (a, b-a, c-a, f(2, 0)-2*b+a, f(1, 1)-b-c+a, f(0, 2)-2*c+a)

for s in (3, 4, 5):
    coords, vectors, count = clique_vectors(s)
    # Complementation permits p <= q. Each chart covers all its integer
    # parameters with x,y >= 0, not just a bounded test grid.
    if s == 3:
        charts = [("q>=p", lambda x,y: (1+x, 1+x+y), lambda p,q: 2*(q+3))]
    else:
        f = 1 << (s % 2)
        charts = [
            ("p<=q<2p", lambda x,y: (1+x+y, 1+x+2*y),
             lambda p,q: f*(p+3)*(q+3)),
            ("q>=2p", lambda x,y: (1+x, 2+2*x+y),
             lambda p,q: f*(1+(q+4)+comb(q+4, 2)))
        ]
    for name, chart, product in charts:
        target = coefficients(lambda x,y: product(*chart(x,y)))
        rows = []
        for v in sorted(vectors):
            def score(x, y):
                p, q = chart(x, y)
                return sum(a*comb(p,u)*comb(q,c) for a,(u,c) in zip(v,coords))
            rows.append((v, coefficients(score)))
        upper = tuple(map(max, zip(*(r for _,r in rows))))
        failures = [(v, r) for v, r in rows if any(b > a for a,b in zip(target,r))]
        print("slack", s, name, "maximal cliques", count, "distinct vectors", len(rows),
              "product coefficients", target, "coordinatewise maxima", upper,
              "violations", len(failures), "one clique attains all", any(r == target for _,r in rows))
        if failures:
            print("failed rows:", failures)
```
