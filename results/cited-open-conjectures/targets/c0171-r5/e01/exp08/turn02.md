```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
import networkx as nx
import sympy as sp

def path_P2(a):
    t = [x+y for x, y in zip([0]+a[:-1], a[1:]+[0])]
    return prod(Fraction(4*(a[i]*a[i+1])**2, t[i]*t[i+1]) for i in range(len(a)-1))

# By coordinatewise monotonicity of the factored P, it suffices to check
# minimal widenings: one interior double, one endpoint triple, or both ends doubled.
for N in (4, 6, 8, 16, 32, 64):
    def profile(*changes):
        a = [1]*N
        for i, size in changes:
            a[i] = size
        return path_P2(a)
    interior = {profile((i, 2)) for i in range(1, N-1)}
    triple = profile((0, 3))
    both = profile((0, 2), (N-1, 2))
    assert min(interior | {triple, both}) == 9
    assert profile((0, 2)) == Fraction(64, 9)
    print("N", N, "P²: interior double", sorted(interior),
          "endpoint triple", triple, "both ends double", both)

# Compute the two endpoint-double gaps directly; normalize away the ordinary
# degree-(2,2) tail edges to expose the certificate independent of path length.
for internal_edge in (False, True):
    residuals, gaps = set(), set()
    for N in range(4, 65, 2):
        G = nx.path_graph(N)
        G.add_edge(N, 1)
        if internal_edge:
            G.add_edge(0, N)
        r = min(nx.eccentricity(G).values())
        hist = Counter(G.degree(u)*G.degree(v) for u, v in G.edges())
        gap = sp.simplify(sum(c/sp.sqrt(p) for p, c in hist.items()) - r)
        assert r == N//2 and gap.is_positive
        hist[4] -= N-4
        residuals.add(tuple(sorted((+hist).items())))
        gaps.add(gap)
    print("endpoint internal edge", internal_edge, "residual histograms", residuals,
          "exact R-rad", gaps)

# For N=2, radius can be 2, but R >= sqrt(n-1) settles n >= 5.
small = [g for g in nx.graph_atlas_g() if 1 <= len(g) <= 3]
for A, B in product(small, repeat=2):
    if len(A)+len(B) > 4:
        continue
    G = nx.disjoint_union(A, B)
    G.add_edges_from(product(range(len(A)), range(len(A), len(G))))
    if nx.radius(G) == 2:
        print("two bags, n <= 4, radius 2:", len(A), len(B),
              "internal edges", A.number_of_edges(), B.number_of_edges(),
              "degree-product histogram", dict(Counter(G.degree(u)*G.degree(v) for u,v in G.edges())))
```
