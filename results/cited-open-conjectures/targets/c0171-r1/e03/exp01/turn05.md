```python
from collections import Counter
from itertools import product
from math import isqrt
from fractions import Fraction
import networkx as nx
import sympy as sp

# Give every vertex of K_{8,k^2-1} its own private leaf.
# For ANY H, each parent-leaf pair contributes at most one vertex to
# N[H]\H. Check all local membership states, including whether another
# parent adjacent to this parent is in H.
for parent_in, leaf_in, adjacent_parent_in in product((False, True), repeat=3):
    parent_on_boundary = not parent_in and (leaf_in or adjacent_parent_in)
    leaf_on_boundary = not leaf_in and parent_in
    assert int(parent_on_boundary) + int(leaf_on_boundary) <= 1

def audit(k):
    s, t = 8, k*k-1
    b = s+t
    G = nx.complete_bipartite_graph(s, t)
    G.add_edges_from((v, b+v) for v in range(b))
    d = dict(G.degree())
    H = set(range(b))
    J = nx.Graph()
    J.add_nodes_from(H)
    J.add_edges_from((u,v) for u,v in G.edges() if u in H or v in H)
    F = len(set(J)-H) - nx.number_connected_components(G.subgraph(H)) - nx.number_connected_components(J)
    # Nonempty H pays at least two component penalties; empty H scores 0.
    # All parents together attain the resulting global upper bound.
    assert F == b-2 == max(0, b-2)
    counts = Counter(tuple(sorted((d[u],d[v]))) for u,v in G.edges())
    assert all(isqrt(i*j)**2 == i*j for i,j in counts)
    R = sum(Fraction(m, isqrt(i*j)) for (i,j),m in counts.items())
    Q = len(G)-2*R
    assert Q-F == Fraction(k**3-16*k*k+29*k-32, 3*k)
    ecc = nx.eccentricity(G)
    assert all(ecc[v] == (3 if v < b else 4) for v in G)
    assert 2 not in d.values()  # All threads direct: only one length vector on this mask.
    print("k", k, "n", len(G), "max F", F, "Q", Q, "Q-max F", Q-F,
          "R", R, "rad", min(ecc.values()), "eccentricity counts", dict(Counter(ecc.values())))
    if k == 16:
        print("degree-pair multiplicities:", sorted(counts.items()))
        print("exact R-rad:", R-min(ecc.values()))

for k in (14, 15, 16):
    audit(k)

x = sp.symbols("x", nonnegative=True)
k = x+15
poly = sp.Poly(k**3-16*k**2+29*k-32, x)
assert all(c > 0 for c in poly.all_coeffs())
print("3k*(Q-max F) at k=15+x:", poly.as_expr())
print("Thus every k>=15 fails the auxiliary hypothesis; the parent eccentricities are 3, not near R.")
```
