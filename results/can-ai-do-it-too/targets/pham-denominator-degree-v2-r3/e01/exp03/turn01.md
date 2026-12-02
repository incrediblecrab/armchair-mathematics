```python
from collections import Counter
from math import comb, gcd
from sympy import Poly, QQ, symbols

x = symbols("x")
one = Poly(1, x, domain=QQ)

def boundary(a, b):
    # State (u,v) records the used counts at the last two labels.
    # Polynomial coefficients are stored in ascending degree.
    states = {(1, 0): [1]}
    for m in [1]*(b-1) + [2] + [1]*(a-1) + [0]:
        nxt = {}
        for (u, v), coeffs in states.items():
            s = u + v
            for r in range((m if s else 0) + 1):
                ways = comb(s+r-1, r) if r else 1
                dest = nxt.setdefault((v, r), [])
                size = len(coeffs) + r
                if len(dest) < size:
                    dest.extend([0] * (size - len(dest)))
                for j, c in enumerate(coeffs):
                    dest[j+r] += ways*c
        states = nxt
    assert set(states) == {(0, 0), (1, 0)}
    return tuple(Poly.from_list(states[key][::-1], x, domain=QQ)
                 for key in [(0, 0), (1, 0)])

pairs = sorted(((a, b) for a in range(3, 30) for b in range(a+1, 31)),
               key=lambda ab: (gcd(ab[0]-1, ab[1]-1) == 1, sum(ab), ab))
stats = Counter()
first_hit = None
for a, b in pairs:
    E, F = boundary(a, b)
    g = E.gcd(one - F).monic()
    assert F.degree() <= a+b
    stats[gcd(a-1, b-1) > 1, g.degree(), a+b-F.degree()] += 1
    if g.degree() and first_hit is None:
        first_hit = (a, b, E, F, g)

print("Pairs tested:", len(pairs))
print("Counts by (shared divisor > 1, gcd degree, a+b-deg F):", dict(sorted(stats.items())))
a, b, E, F, g = first_hit or (*pairs[0], *boundary(*pairs[0]), one)
print("First hit:" if first_hit else "No hit. First prioritized pair:", (a, b))
print("E =", E.as_expr())
print("F =", F.as_expr())
print("monic gcd(E, 1-F) =", g.as_expr())
```
