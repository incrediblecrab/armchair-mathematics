```python
from collections import Counter
from itertools import product
import sympy as sp

a, b, x, m, t, z = sp.symbols("a b x m t z")
for D, e in [((0, 1, 3), 2), ((2, 4, 5), 6), ((0, 1, 2, 4), 3)]:
    d = len(D)
    shifts = []
    for s in range(7):
        h = (e + s) % 7
        mask = (1 << h) | sum(1 << ((i+s) % 7) for i in D)
        shifts.append((mask, h))

    # A sole feasible shift with a marked exception forces a canonical
    # clique. Otherwise either every profile is ambiguous, or a sole
    # shift in one profile forces every profile to admit that shift.
    roots = [Counter(), Counter()]
    for p in product(range(4), repeat=7):
        support = sum(1 << i for i in range(7) if p[i])
        possible = [s for s, (mask, h) in enumerate(shifts)
                    if not (support & ~mask) and p[h] <= 2]
        if not any(p[shifts[s][1]] <= 1 for s in possible):
            continue
        if len(possible) == 1 and p[shifts[possible[0]][1]] == 1:
            continue
        term = p.count(2), p.count(3)
        if len(possible) > 1:
            roots[0][term] += 1
        if 0 in possible:
            roots[1][term] += 1

    print("pattern", D, e)
    for name, c in zip(("all ambiguous", "all admit shift zero"), roots):
        W = sum(n*a**i*b**j for (i, j), n in c.items())
        gap = 2*(2+a+b)**d - W
        print(name, "profiles", sum(c.values()),
              "weight at m=3", W.subs({a: 2, b: 4}),
              "gap in x=2^m and m:",
              sp.collect(sp.expand(gap.subs({a: m-1, b: x-m-1})), x))
        for start in range(3, 22):
            # For m=start+t, b=2^m-m-1 >= b(start)+(2^start-1)*t.
            # Coefficient positivity gives an exact all-m certificate.
            P = sp.Poly(gap.subs({a: start-1+t,
                                  b: 2**start-start-1+(2**start-1)*t+z}), t, z)
            if min(P.coeffs()) >= 0 and P.eval({t: 0, z: 0}) > 0:
                early = [int(gap.subs({a: k-1, b: 2**k-k-1}))
                         for k in range(3, start)]
                assert all(g > 0 for g in early)
                print("positive for all m >=", start, "; earlier gaps", early,
                      "; constant", P.coeff_monomial(1),
                      "; minimum nonzero coefficient", min(P.coeffs()))
                break
        else:
            print("no coefficient-positivity certificate in tested range")
```
