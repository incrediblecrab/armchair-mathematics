```python
from itertools import combinations
import networkx as nx
import sympy as s

z = (0, 0)
V = [z] + [(i, j) for i in (1, 2) for j in range(1, 17)]
G = nx.Graph()
G.add_nodes_from(V)
for i in (1, 2):
    for j, k in combinations(range(1, 17), 2):
        if (j, k) != (1, 2):
            G.add_edge((i, j), (i, k))
    G.add_edge(z, (i, 1))

n = len(V)
A = s.Matrix(n, n, lambda r, c: int(G.has_edge(V[r], V[c])))
L = s.diag(*[sum(A.row(r)) for r in range(n)]) - A
print("n, m, connected:", n, sum(A)//2, nx.is_connected(G))

U = s.Matrix(n, 2, lambda r, c: int(V[r][0] == c + 1))
print("U^T U:", U.T * U, "U^T A U:", U.T * A * U)

# det(tI + 67I - 4L) has a nonnegative root iff some 4*mu >= 67.
t = s.symbols("t")
p = (4*L - 67*s.eye(n)).charpoly(t).as_poly()
print("det(tI + 67I - 4L):", s.factor(p.as_expr()))
print("all coefficients strictly positive:", all(c > 0 for c in p.all_coeffs()))
```
