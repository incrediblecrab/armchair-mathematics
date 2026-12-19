```python
from itertools import chain
from fractions import Fraction

def four_terms(n):
    m = 5 * n
    t = 20 * m + 9
    terms = []
    for r in range(4):
        v = t - (5 * m * r + r * (r + 1) // 2)
        x = [0] * (v + 1)
        x[0] = 1
        if r == 0:
            x[1] = -1  # numerator 1-q
        for j in chain(range(2, m - r + 1), range(2, r + 1),
                       (2 * m - 1, 3 * m - 1)):
            for u in range(j, v + 1):
                x[u] += x[u - j]
        terms.append(x[v])
    return t, terms

ns = [*range(61, 121), 150, 200, 300, 450, 600]
samples = {61, 90, 120, 150, 200, 300, 450, 600}
ratios = []
zeros = []
for n in ns:
    t, (a0, a1, a2, a3) = four_terms(n)
    even, odd = a0 + a2, a1 + a3
    if odd > even:
        print("COUNTEREXAMPLE (n,t,A0,A1,A2,A3):", (n, t, a0, a1, a2, a3))
        print("exact coefficient:", even - odd)
        break
    if even == odd:
        zeros.append(n)
    ratios.append(Fraction(odd, even))
    if n == 61:
        print("first exact coefficient:", n, t, even - odd, flush=True)
    if n in samples:
        print("n, t, floor(even/odd):", n, t, even // odd, flush=True)
else:
    peak = max(range(len(ns)), key=ratios.__getitem__)
    print("tested:", len(ns), "negative: 0", "zero at:", zeros)
    print("maximum odd/even:", ratios[peak], "at n =", ns[peak])
    print("strict ratio decreases:", sum(x > y for x, y in zip(ratios, ratios[1:])),
          "of", len(ns) - 1)
```
