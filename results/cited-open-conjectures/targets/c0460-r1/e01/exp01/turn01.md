```python
from collections import Counter
from itertools import product
from math import isqrt
import networkx as nx
import sympy as s

def measure(q, h, g):
    L = 2*(h-1) + g
    N = q*L
    G = nx.cycle_graph(N)
    for i in range(q):
        G.add_edges_from((N+i, i*L+2*j) for j in range(h))

    counts = Counter(tuple(sorted((G.degree[u], G.degree[v]))) for u, v in G.edges)
    R = sum(c/s.sqrt(a*b) for (a, b), c in counts.items())
    H = sum(c*(1/s.sqrt(a)-1/s.sqrt(b))**2 for (a, b), c in counts.items())

    # Rotation by one block preserves adjacency, so these BFS sources
    # represent every vertex, including the hubs.
    ecc = [max(nx.single_source_shortest_path_length(G, v).values())
           for v in [*range(L), N]]
    r = min(ecc)
    S = len(G) - 2*r
    e = h*(1-s.sqrt(6)/3) - s.sqrt(s.Rational(h, 3))
    assert 2*r == q*(g+2), (q, h, g, r)
    assert s.expand(R - s.Rational(N, 2) + q*e) == 0
    assert s.expand(H - q*(1+2*e)) == 0 and S == q*(2*h-3)
    return G, N, counts, r, R, s.expand(R-r+1)

grid = list(product((1, 2, 3, 4, 7), (3, 4, 9, 10, 11, 24), (2, 4, 8, 12)))
margins = [measure(*p)[-1] for p in grid]
print("Exact formula checks passed:", len(grid))
print("Minimum R-r+1:", min(margins), "at", grid[margins.index(min(margins))])

# Certify the first q for which q*e(10)>1 by rational bounds on both roots.
B = 10**8
a, b = isqrt(6*B*B), isqrt(30*B*B)
lo = 10 - s.Rational(10*(a+1)+(b+1), 3*B)
hi = 10 - s.Rational(10*a+b, 3*B)
assert 0 < lo and 107*hi < 1 < 108*lo
print("Certified interval for e(10):", lo, "< e(10) <", hi)

G, N, counts, r, R, margin = measure(108, 10, 2)
P = G.subgraph(range(N-1))
assert P.number_of_edges() == N-2 and all(P.has_edge(i, i+1) for i in range(N-2))
print("(q,h,g)=(108,10,2): n, m, N =", len(G), G.number_of_edges(), N)
print("Degree-pair edge counts:", dict(sorted(counts.items())))
print("rad =", r, "; R =", R, "; R-rad+1 =", margin)
print("Induced path length =", N-2, "; half its length minus R =", (N-2)//2 - R)
```
