```python
from collections import Counter
import networkx as nx
import sympy as s

q = s.sqrt
d = s.symbols("d", integer=True, positive=True)
S = s.symbols("S", nonnegative=True)
delta = (1 + S)/q(d + 1) - S/q(d)
slack = (d - S)*(1/q(d) - 1/q(d + 1))
residual = s.simplify(s.together(delta - (q(d + 1) - q(d)) - slack))
print("General leaf-increment identity, residual:", residual)
assert residual == 0

def certificate(G):
    pairs = Counter(tuple(sorted((G.degree[u], G.degree[v]))) for u, v in G.edges)
    R = sum(count/q(a*b) for (a, b), count in pairs.items())
    ecc = nx.eccentricity(G)
    return pairs, R, min(ecc.values()), max(ecc.values())

print("P2 (degree pairs, R, radius, diameter):", certificate(nx.path_graph(2)))
tested = 0
for D in range(2, 17):
    P = nx.path_graph(D + 1)
    _, R0, r0, D0 = certificate(P)
    assert D0 == D and r0 == (D + 1)//2
    assert s.simplify(R0 - ((s.Integer(D) - 2)/2 + q(2))) == 0
    gaps = []
    for i in range(1, D):
        G = P.copy()
        G.add_edge(i, D + 1)
        pairs, R, r, diameter = certificate(G)
        assert (r, diameter) == (r0, D)
        gaps.append(s.expand(R - r))
        tested += 1
        if D == 3 and i == 1:
            print("D=3 witness:", sorted(G.edges()), sorted(pairs.items()),
                  "R =", R, "eccentricities =", dict(nx.eccentricity(G)))
    differences = [s.simplify(g - gaps[0]) for g in gaps]
    assert all(x == 0 or x.is_positive for x in differences)
    minimizers = [i for i, x in enumerate(differences, 1) if x == 0]
    assert set(minimizers) == {1, D - 1}
    if D <= 5:
        print("D =", D, "minimizing sites =", minimizers, "exact minimum gap =", gaps[0])

coarse = q(3) - s.Rational(3, 2)
sharp_odd = 2/q(3) + 1/q(6) + 1/q(2) - 2
improvement = (1 - 1/q(2))*(1/q(2) - 1/q(3))
assert s.simplify(sharp_odd - coarse - improvement) == 0
print("First attachments checked:", tested)
print("Odd-D sharp gap minus proposed bound factors as:", improvement)
```
