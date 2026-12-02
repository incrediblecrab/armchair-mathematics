```python
from collections import Counter
from itertools import product
from math import comb, factorial
import networkx as nx
import sympy as sp

G = nx.complete_graph(range(1, 15))
G.remove_edges_from((u, u + 1) for u in range(1, 15, 2))
parts = sorted(tuple(sorted(c)) for c in nx.connected_components(nx.complement(G)))
assert nx.is_connected(G) and all(len(c) == 2 for c in parts)
d = len(G) - 1  # Connected edge differences span the zero-sum hyperplane.
print("parts:", parts, "edges:", G.number_of_edges(), "dimension:", d)

# By the edge-vector definition, polar potentials satisfy |z_u-z_v| <= 1
# on edges; fix z_1=0 modulo constants. At a polar vertex the tight edges
# connect (otherwise one component can shift both ways), so z is integral.
# Diameter two gives range <= 2. Range <= 1 tests sum(x_i^+) <= s on
# zero-sum x. At range 2 the extremes must be one missing pair, with all
# other potentials at the midpoint, testing |x_u-x_v| <= s. Conversely
# every 0/1 potential and every such pair potential is feasible.
def lattice_count(s):
    local = Counter()
    for a, b in product(range(-s, s + 1), repeat=2):
        if abs(a - b) <= s:
            local[max(a, 0) + max(b, 0), max(-a, 0) + max(-b, 0)] += 1
    dp = {(0, 0): 1}
    for _ in parts:
        nxt = Counter()
        for (p, n), ways in dp.items():
            for (i, j), multiplicity in local.items():
                if p + i <= s and n + j <= s:
                    nxt[p + i, n + j] += ways * multiplicity
        dp = nxt
    return sum(dp[t, t] for t in range(s + 1))

counts = [lattice_count(s) for s in range(d + 1)]
print("H(0),...,H(13):", counts)

# Newton interpolation from lattice counts, without using the proposed h_k.
x, y = sp.symbols("x y")
row, expr = counts, 0
for k in range(d + 1):
    expr += row[0] * sp.prod(x - j for j in range(k)) / factorial(k)
    row = [b - a for a, b in zip(row, row[1:])]
H = sp.Poly(expr, x, domain=sp.QQ)
assert H.degree() == d and all(H.eval(s) == n for s, n in enumerate(counts))
h = [sum((-1)**j * comb(d + 1, j) * counts[k-j] for j in range(k + 1))
     for k in range(d + 1)]
print("reconstructed h:", h)

F = sp.Poly((sp.I**(-d) * H.as_expr().subs(x, -sp.S.Half + sp.I*y)).expand(),
            y, domain=sp.QQ)
t = sp.Rational(5, 8)
print("F'^2 - F F'' at 5/8:", F.diff().eval(t)**2 - F.eval(t)*F.diff().diff().eval(t))

# Independent exact count of roots on R, including a multiplicity check.
chain = F.sturm()
for side in (-1, 1):
    signs = [int(sp.sign(p.LC())) * side**p.degree() for p in chain]
    print("Sturm signs at", side, "infinity:", signs,
          "variations:", sum(a != b for a, b in zip(signs, signs[1:])))
print("degree gcd(F,F'):", F.gcd(F.diff()).degree())
```
