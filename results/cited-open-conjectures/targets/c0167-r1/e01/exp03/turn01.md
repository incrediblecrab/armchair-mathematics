```python
import networkx as nx
import sympy as S

# Derive the clique contribution by counting edges with 0, 1, or 2
# endpoints adjacent to the connector. Their weight multipliers are
# 1, 1-u, and (1-u)^2 relative to the original weight 1/(k-1).
k, s, u = S.symbols("k s u", positive=True)
inside = ((k-s)*(k-s-1) + 2*s*(k-s)*(1-u) + s*(s-1)*(1-u)**2)/(k-1)
correction = -2*s*u + s*(s-1)*u**2/(k-1)
assert S.cancel(inside - k - correction) == 0
print("Exact gap: sqrt(2*s/k) +", correction, "with u = 1-sqrt(1-1/k)")

checked = 0
for K in range(2, 11):
    for M in range(1, K+1):
        G = nx.disjoint_union(nx.complete_graph(K), nx.complete_graph(K))
        G.add_edges_from((2*K, i+j) for i in (0, K) for j in range(M))
        A = S.Matrix(nx.to_numpy_array(G, dtype=int).tolist())
        coeff = (A - (K-1)*S.eye(2*K+1)).charpoly().all_coeffs()
        signs = [S.sign(c) for c in coeff if c != 0]
        # Exactly one positive shifted eigenvalue by Descartes, and a zero.
        assert coeff[-1] == 0 and sum(a != b for a,b in zip(signs, signs[1:])) == 1
        R = sum(1/S.sqrt(G.degree(i)*G.degree(j)) for i,j in G.edges)
        U = 1-S.sqrt(S.Rational(K-1, K))
        gap = S.sqrt(S.Rational(2*M, K)) + correction.subs({k: K, s: M, u: U})
        assert S.expand(R - K - gap) == 0
        checked += 1
print("Direct adjacency and edge-sum checks:", checked)

# Compare endpoint gaps: for t=1/sqrt(k), this polynomial has the
# sign of gap(s=1)-gap(s=k), by difference of squares.
t = S.symbols("t", real=True)
p = 4*(1-t*t) - (1+S.sqrt(2)-S.sqrt(2)*t)**2
print("Endpoint comparison:", S.factor(p, extension=S.sqrt(2)))
print("Endpoint crossover k:", S.simplify(1/((4-S.sqrt(2))/6)**2))
```
