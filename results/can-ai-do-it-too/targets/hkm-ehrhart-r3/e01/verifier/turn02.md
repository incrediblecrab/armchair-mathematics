```python
from collections import Counter
from itertools import combinations, product
from math import comb, factorial
import sympy as sp

V = range(1, 15)
E = {(u, v) for u, v in combinations(V, 2) if not (u % 2 and v == u + 1)}
parts = sorted(set(combinations(V, 2)) - E)
assert sorted(v for pair in parts for v in pair) == list(V)
d = 13  # Connected graph: its edge differences span the zero-sum hyperplane.

# Modulo constants the polar is |z_u-z_v| <= 1 on E. At a vertex its
# tight edges connect, or a tight component could shift in both directions.
# Hence its levels are integral after translation, and span at most 2
# by diameter 2. At span 2 the extremes must be a missing pair, with all
# others at the midpoint. All binary potentials and these pair potentials
# are feasible. Thus x in sP iff sum(x)=0, sum(x^+)<=s, and each missing
# pair satisfies |x_u-x_v|<=s.
def count(s):
    block = Counter((max(a, 0) + max(b, 0), max(-a, 0) + max(-b, 0))
                    for a, b in product(range(-s, s + 1), repeat=2)
                    if abs(a - b) <= s)
    dp = {(0, 0): 1}
    for _ in parts:
        nxt = Counter()
        for (p, n), m in dp.items():
            for (i, j), c in block.items():
                if p + i <= s and n + j <= s:
                    nxt[p + i, n + j] += m * c
        dp = nxt
    return sum(dp[t, t] for t in range(s + 1))

values = [count(s) for s in range(d + 1)]
h = [sum((-1)**j * comb(d + 1, j) * values[k-j] for j in range(k + 1))
     for k in range(d + 1)]
print("edges, parts:", len(E), parts)
print("counts:", values)
print("recovered numerator:", h)

x, y = sp.symbols("x y")
row, expr = values, 0
for k in range(d + 1):
    expr += row[0] * sp.prod(x-j for j in range(k)) / factorial(k)
    row = [b-a for a, b in zip(row, row[1:])]
H = sp.Poly(expr, x, domain=sp.QQ)
F = sp.Poly((sp.I**(-d) * H.as_expr().subs(x, -sp.S.Half + sp.I*y)).expand(),
            y, domain=sp.QQ)
t = sp.Rational(5, 8)
print("Laguerre value:", F.diff().eval(t)**2 - F.eval(t)*F.diff().diff().eval(t))
chain = F.sturm()
for side in (-1, 1):
    signs = [int(sp.sign(p.LC())) * side**p.degree() for p in chain]
    print("Sturm variations at", side, "infinity:",
          sum(a != b for a, b in zip(signs, signs[1:])))
print("degree, gcd degree:", F.degree(), F.gcd(F.diff()).degree())
```
