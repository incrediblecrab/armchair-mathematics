```python
from collections import Counter
from itertools import product
from math import comb

import networkx as nx
import sympy as sp

G = nx.complete_graph(range(1, 17))
G.remove_edges_from((2*j - 1, 2*j) for j in range(1, 9))
pairs = sorted(nx.non_edges(G))
assert nx.diameter(G) == 2
assert sorted(v for pair in pairs for v in pair) == list(range(1, 17))
d = len(G) - 1  # Connected edge differences span the zero-sum hyperplane.

# From the convex hull definition, polar potentials u satisfy
# |u_v-u_w| <= 1 on edges. Fix one coordinate to zero. At a polar vertex
# the tight edges connect the graph (otherwise a component can be shifted
# in either direction), so all coordinates are integers. Translate min(u)
# to zero: diameter two gives max(u) <= 2. All binary potentials are
# feasible. If the range is two, the minimum and maximum must be mates,
# and every other coordinate is one. On sum(x)=0, these potentials give
# exactly the tests sum(x_positive) <= s and |x_v-x_w| <= s for mates.
def lattice_count(s):
    dp = {(0, 0): 1}
    for v, w in pairs:
        choices = Counter()
        for a, b in product(range(-s, s + 1), repeat=2):
            p = max(a, 0) + max(b, 0)
            n = max(-a, 0) + max(-b, 0)
            if abs(a - b) <= s and max(p, n) <= s:
                choices[p, n] += 1
        nxt = Counter()
        for (p, n), count in dp.items():
            for (i, j), multiplicity in choices.items():
                if p + i <= s and n + j <= s:
                    nxt[p + i, n + j] += count * multiplicity
        dp = nxt
    return sum(dp.get((t, t), 0) for t in range(s + 1))

counts = [lattice_count(s) for s in range(d + 1)]
assert counts[1] == 1 + 2 * G.number_of_edges()

# Interpolate independently of the proposed numerator.
x = sp.symbols("x")
X = sp.Poly(x, x, domain=sp.QQ)
basis = X**0
H = 0 * X
row = counts[:]
for j in range(d + 1):
    H += row[0] * basis
    row = [b - a for a, b in zip(row, row[1:])]
    basis = (basis * (X - j)).mul_ground(sp.Rational(1, j + 1))
assert H.degree() == d and all(H.eval(j) == c for j, c in enumerate(counts))

h = [sum((-1)**k * comb(d + 1, k) * counts[j-k] for k in range(j+1))
     for j in range(d+1)]
claimed_h = [comb(15, j)**2 - (16*comb(13, j-1) if 1 <= j <= 14 else 0)
             for j in range(16)]

shifted = H.shift(-sp.Rational(1, 2))
F = sp.Poly(sum(c * sp.I**(j-d) * x**j for (j,), c in shifted.terms()),
            x, domain=sp.QQ)
q = sp.Rational(5, 8)
f, fp, fpp = (p.eval(q) for p in (F, F.diff(), F.diff().diff()))
print("h from lattice counts:", h)
print("matches proposed h:", h == claimed_h)
print("F, F', F'' at 5/8:", f, fp, fpp)
print("F'^2 - F F'':", fp**2 - f*fpp)
```
