```python
from collections import Counter
import networkx as nx
import sympy as s

def randic(G):
    d = dict(G.degree())
    products = Counter(d[u] * d[v] for u, v in G.edges())
    return s.simplify(sum(k / s.sqrt(p) for p, k in products.items()))

# H = K_{15,t^2}; mark exactly the side of size t^2.
for t in (14, 15, 16):
    a, b = 15, t*t
    A, B = range(a), range(a, a+b)
    H = nx.complete_bipartite_graph(a, b)
    assert not list(nx.articulation_points(H)) and not list(nx.bridges(H))
    G = H.copy()
    G.add_edges_from((v, v+b) for v in B)

    # At least one A-vertex must be internal to join distinct B-vertices.
    # This double star attains the resulting upper bound a-1 on unmarked leaves.
    T = nx.Graph()
    T.add_edges_from((A[0], v) for v in B)
    T.add_edges_from((u, B[0]) for u in A[1:])
    assert nx.is_tree(T) and set(T) == set(H)
    U = sum(T.degree(u) == 1 for u in A)
    assert U == a-1
    L = b + U

    R = randic(G)
    n = len(G)
    Q = n - 2*R
    Qcore = a*b*(1/s.sqrt(b) - 1/s.sqrt(a+1))**2
    credit = b*(2/s.sqrt(a+1) - s.Rational(1, a+1))
    excess = s.simplify(2 + Qcore - U - credit)
    assert excess == Q-(L-2)

    # Every core edge is in one orbit, including after attaching the leaves.
    J = G.copy()
    J.remove_edge(A[0], B[0])
    delta = s.simplify(randic(J) - R)
    # Strict lower bound from 1/sqrt(d-1)-1/sqrt(d) > 1/(2*d*sqrt(d)).
    lower = ((s.Rational(b-1, 2*b) + s.Rational(a-1+t, 2*(a+1)) - 1)
             / (t*s.sqrt(a+1)))
    assert lower > 0 and (delta-lower).is_positive

    ecc = nx.eccentricity(G)
    classes = [dict(Counter(ecc[v] for v in S))
               for S in (A, B, range(a+b, n))]
    print(f"t={t}: n={n}, U={U}, L={L}, Qcore={Qcore}, mark_credit={credit}, "
          f"Q-(L-2)={excess}, deletion_delta={delta} > {lower} > 0")
    print(f"  ecc(A,B,pendants)={classes}, R={R}, rad={min(ecc.values())}, "
          f"Q={Q}, n-2rad={n-2*min(ecc.values())}")
```
