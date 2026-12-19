```python
import sympy as sp
import networkx as nx
from itertools import combinations

# Check the normalized cosine recurrence symbolically, with x=q^(-t).
s, z, x, t = sp.symbols("s z x t", positive=True)
q = s**2
k = (q/z - 1)/(q - 1)
theta = s*(1/z - 1)/(q - 1)
E = lambda x: (s-z)*(1-x)/((s-1)*(1-z))
O = lambda x: 1 + E(x)/s
ce, co = (1/x-1)/(q-1), (q/x-1)/(q-1)
residuals = [
    ce*O(q*x) + (k-ce)*O(x) - theta*E(x) - k,
    co*E(x) + (k-co)*E(x/q) - theta*O(x) - k,
]
print("S0, S1; even, odd recurrence residuals:",
      E(1), O(1), *map(sp.factor, residuals))
print("even denominator relative increment:", sp.factor(E(x/q)/E(x)-1))
print("odd squared numerator growth minus (t+1)/t:",
      sp.factor(((2*t+3)/(2*t+1))**2-(t+1)/t))
print("S_(d-1), S_d, difference:",
      *map(sp.factor, [E(z), O(z), O(z)-E(z)]))

# Independently construct the r=2, q=2 incidence graph in F_2^5.
# Integers encode vectors; XOR is addition. Subspaces here include zero.
V = range(32)
planes = {frozenset((0, a, b, a ^ b)) for a, b in combinations(range(1,32), 2)}
G = nx.Graph()
for U in planes:
    for v in V:
        if v not in U:
            G.add_edge(U, U.union(a ^ v for a in U))

rows = {}
for root, dist in nx.all_pairs_shortest_path_length(G):
    assert len(dist) == len(G)
    for U, i in dist.items():
        row = tuple(sum(dist[W] == i+j for W in G[U]) for j in (-1,0,1))
        assert rows.setdefault(i, row) == row
d = max(rows)
B = sp.Matrix(d+1, d+1, lambda i,j: rows[i][j-i+1] if abs(j-i)<=1 else 0)
print("vertices, edges, (c_i,a_i,b_i):", len(G), G.number_of_edges(),
      [rows[i] for i in range(d+1)])
print("layer characteristic polynomial:", sp.factor(B.charpoly().as_expr()))
lam = sorted(B.eigenvals())[-2]
u = [sp.Integer(1), lam/rows[0][2]]
for i in range(1,d):
    c,a,b = rows[i]
    u.append(sp.simplify(((lam-a)*u[i]-c*u[i-1])/b))
assert sp.simplify(lam*u[d]-rows[d][0]*u[d-1]-rows[d][1]*u[d]) == 0
R = {i: sp.radsimp(i*i*(1-u[1])/(1-u[i])) for i in range(d//2+1,d+1)}
print("theta_1, cosines:", lam, u)
print("eligible scores:", R)
print("unique winning distance:", [i for i in R if R[i] == max(R.values())])
```
