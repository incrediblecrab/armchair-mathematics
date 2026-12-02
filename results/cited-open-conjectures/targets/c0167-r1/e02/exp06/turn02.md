```python
from collections import Counter
from fractions import Fraction as F
from math import isqrt
import networkx as nx
import sympy as sp

# Try to certify the sharp uniform gaps g for all groups of order >=3.
# Write C for the exact contribution of adjacencies between two F-edges.
a, b, z = sp.symbols("a b z")
for kind, g in (("clique", sp.Rational(3, 2)), ("star", sp.Rational(2, 3))):
    for region, t, h in (("t>=3", a+3, b+1), ("t=2,h>=2", 2, b+2)):
        k = 1+h*(t+1)+z
        S, p, C = ((t*(t+1), 2*t, h*(t*t-1)/2) if kind == "clique"
                   else (2*t, t+1, h*t*(t-1)/(t+1)))
        u = C-g
        # If both expressions are positive, y < k+C-g.
        exprs = (k+u-p, (u*u+(k+1)*u+1)*(k+u-p)-2*h*S)
        for name, expr in zip(("above pole", "root polynomial"), exprs):
            num, den = sp.cancel(expr).as_numer_denom()
            N, D = (sp.Poly(v, a, b, z) for v in (num, den))
            print(kind, region, name, "numerator/denominator constants:",
                  N.TC(), D.TC(), "minimum nonzero coefficients:",
                  min(N.coeffs()), min(D.coeffs()))
            assert min(N.coeffs()+D.coeffs()) > 0 and min(N.TC(), D.TC()) > 0

# For t=2,h=1 (and the common t=1 branch), the large-k argument uses
# sqrt((k-1+t)*p) <= k-1 and (k+1)*(k-p) >= 4*(k-1) for k>=8.
k = z+8
for expr in ((k-1)**2-4*(k+1), (k+1)*(k-4)-4*(k-1)):
    print("large-k polynomial:", sp.expand(expr))
    assert min(sp.Poly(expr, z).all_coeffs()) > 0

# Check the remaining small exceptions directly from the line graph, not
# from the spoke-count formula. Certify the slightly stronger G > C+1/10.
D = 10**12
for kind, t in (("edge", 1), ("clique", 2), ("star", 2)):
    rows = []
    for k in range(t+2, 8):
        for h in range(1, (k-1)//2+1 if t == 1 else 2):
            H = nx.Graph()
            for side in (0, 1):
                center = ("c", side)
                H.add_edge(center, "shared")
                H.add_edges_from((center, (side, i)) for i in range(k-1))
                for j in range(h):
                    group = [(side, j*(t+1)+i) for i in range(t+1)]
                    if kind == "star":
                        H.add_edges_from((group[0], v) for v in group[1:])
                    else:
                        H.add_edges_from((v, w) for i, v in enumerate(group) for w in group[:i])
            L = nx.line_graph(H)
            counts = Counter(L.degree(v)*L.degree(w) for v,w in L.edges)
            Rlo = F(sum(m*isqrt(D*D//x) for x,m in counts.items()), D)
            S, p, C = ((2*t, t+1, F(h*t*(t-1), t+1)) if kind == "star"
                       else (t*(t+1), 2*t, F(h*(t*t-1), 2)))
            q = F((100*(Rlo-C-F(1,10)))//1, 100)
            x = q-k
            value = (x*x+(k+1)*x+1)*(q-p)-2*h*S
            assert q > p and value > 0
            rows.append((k, h, str(q)))
    print(kind, "small-case separators q, with y<q<=R-C-1/10:", rows)
```
