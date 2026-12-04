```python
from collections import Counter
from itertools import product
from fractions import Fraction
import sympy as sp

m, x, t, z = sp.symbols("m x t z")

for D, e in [((0, 1, 3), 2), ((2, 4, 5), 6), ((0, 1, 2, 4), 3)]:
    d = len(D)
    shifts = [({(i+s) % 7 for i in D}, (e+s) % 7) for s in range(7)]
    counts = [Counter(), Counter()]

    # Bound arbitrary families directly, without assuming mark compression.
    # A hole set with just one feasible shift residue and a nonempty
    # exceptional fibre forces one actual translate for the whole family.
    for p in product(range(3), repeat=7):  # empty, singleton, multiple
        support = {i for i in range(7) if p[i]}
        possible = [s for s, (F, h) in enumerate(shifts)
                    if support <= F | {h} and p[h] <= 1]
        if not possible or (len(possible) == 1 and p[shifts[possible[0]][1]]):
            continue
        term = p.count(1), p.count(2)
        if len(possible) > 1:
            counts[0][term] += 1
        if 0 in possible:
            counts[1][term] += 1

    # Independently enumerate actual hole sets in the 21-element group.
    n = 21
    A = {i for i in range(n) if i % 7 in D} | {e}
    feasible = {}
    for j in range(n):
        mask = sum(1 << ((i+j) % n) for i in A)
        H = mask
        while True:
            feasible[H] = feasible.get(H, 0) | (1 << (j % 7))
            if H == 0:
                break
            H = (H-1) & mask
    direct = [0, 0]
    for H, S in feasible.items():
        if S.bit_count() == 1:
            h = shifts[S.bit_length()-1][1]
            if any(H >> i & 1 for i in range(h, n, 7)):
                continue
        direct[0] += S.bit_count() > 1
        direct[1] += S & 1

    print("pattern", D, e, "actual hole counts at m=3", direct)
    for k, c in enumerate(counts):
        W = sp.expand(sum(v*m**i*(x-m-1)**j for (i,j), v in c.items()))
        w3 = int(W.subs({m: 3, x: 8}))
        assert w3 == direct[k]
        goal = 2*x**d
        gap = sp.expand(goal-W)
        print(("ambiguous", "common residue 0")[k],
              "canonical minus count =", sp.collect(gap, x))
        # x=2^m, t=m-3, z=2^m-8(1+t) >= 0 for every integer m>=3.
        def positive_certificate(P):
            Q = sp.Poly(P.subs({m: 3+t, x: 8+8*t+z}), t, z)
            return min(Q.coeffs()), Q.coeff_monomial(1)
        print("gap (min nonzero coefficient, constant)", positive_certificate(gap))
        ratio = Fraction(w3, 2*8**d)
        scaled_gap = ratio.numerator*goal-ratio.denominator*W
        print("uniform ratio candidate", ratio, "certificate",
              positive_certificate(scaled_gap))
```
