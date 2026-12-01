```python
from collections import Counter
from math import comb
from sympy import Poly, QQ, factor, primerange, symbols

x = symbols("x")
one = Poly(1, x, domain=QQ)

def reset_polynomials(a, b):
    # State (i,j) records copies used at the two preceding heights.
    states = {(0, 1): [1]}
    for m in [1]*(b-2) + [2] + [1]*(a-1) + [0, 1]:
        nxt = {}
        for (i, j), coeff in states.items():
            q = i + j  # no initial insertion slot
            for t in range((m if q else 0) + 1):
                ways = comb(q+t-1, t) if t else 1
                dest = nxt.setdefault((j, t), [])
                size = len(coeff) + t
                if len(dest) < size:
                    dest.extend([0] * (size - len(dest)))
                for d, c in enumerate(coeff):
                    dest[d+t] += ways * c
        states = nxt
    assert set(states) == {(0, 0), (0, 1)}
    return tuple(Poly.from_list(states[0, t][::-1], x, domain=QQ) for t in (0, 1))

hits = []
hist = Counter()
for p in primerange(5, 48):
    for a in range(2, p-1):
        b = p-a
        E, F = reset_polynomials(a, b)
        assert E.degree() == p-1 and F.degree() == p
        G = E.gcd(one-F)
        hist[G.degree()] += 1
        if (a, b) == (2, 3):
            print("Example (2,3): E =", E.as_expr(), "; F =", F.as_expr(), "; gcd =", G.as_expr())
        if G.degree():
            hits.append((a, b, G.degree()))
            if len(hits) == 1:
                print("First witness (a,b) =", (a, b))
                print("E =", E.as_expr())
                print("F =", F.as_expr())
                print("gcd (monic) =", factor(G.as_expr()))
                Q = (one-F).exquo(G)
                print("Clearing denominator, normalized at 0 =", (Q / Q.eval(0)).expand())
                print("Denominator degree bound =", Q.degree(), "<", p)

assert sum(hist.values()) == 284
print("Ordered pairs tested:", sum(hist.values()))
print("gcd degree -> count:", dict(sorted(hist.items())))
print("All hits (a,b,gcd degree):", hits)
```
