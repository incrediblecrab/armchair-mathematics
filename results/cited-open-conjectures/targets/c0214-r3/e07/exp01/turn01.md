```python
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial
from sympy import Matrix

def shifted_columns(lam):
    mu = (8, 1, 0, 0, 0, 0)
    return [range(i + cut, i + length)
            for i, (cut, length) in enumerate(zip(mu, lam), 1)]

def row_counter(cols, t):
    rows = [list(combinations_with_replacement(range(t), len(cs))) for cs in cols]
    parents = []
    for i in range(1, len(cols)):
        upper, lower = cols[i-1], cols[i]
        overlap = [(c - upper.start, c - lower.start) for c in lower if c in upper]
        parents.append([
            [j for j, a in enumerate(rows[i-1]) if all(a[p] <= b[q] for p, q in overlap)]
            for b in rows[i]
        ])

    def count(e):
        ways = [1] * len(rows[0])
        for i, pred in enumerate(parents, 1):
            ways = [sum(ways[j] for j in js) if i < 2 or b[0] == e[i-2] else 0
                    for b, js in zip(rows[i], pred)]
        return sum(ways)
    return count

def determinant(lam, t, e):
    starts = [(8, 1), (1, 2)] + [(1, i + v) for i, v in enumerate(e, 3)]
    def paths(dx, dy):
        return comb(dx + dy, dx) if min(dx, dy) >= 0 else 0
    return int(Matrix([[paths(c - x, t + j - 1 - y) for j, c in enumerate(lam, 1)]
                       for x, y in starts]).det(method="domain-ge"))

def strict_chain_counts(cols):
    cells = [(r, c) for r, cs in enumerate(cols) for c in cs]
    ideals = [0]
    for k, (r, c) in enumerate(cells):
        required = sum(1 << j for j, (s, b) in enumerate(cells[:k])
                       if (s == r and b < c) or (s < r and b == c))
        ideals += [a | (1 << k) for a in ideals if a & required == required]
    pred = [[j for j, b in enumerate(ideals) if b != a and b & a == b] for a in ideals]
    full = ideals.index((1 << len(cells)) - 1)
    ways = [int(a == 0) for a in ideals]
    C = []
    for _ in cells:
        ways = [sum(ways[j] for j in js) for js in pred]
        C.append(ways[full])
    return C

for m in (10, 11, 12):
    lam = (m, 8, 6, 4, 2, 1)
    cols = shifted_columns(lam)
    totals = {}
    for t in (2, 3, 4):
        count = row_counter(cols, t)
        tuples = list(combinations_with_replacement(range(t), 4))
        direct = {e: count(e) for e in tuples}
        det = {e: determinant(lam, t, e) for e in tuples}
        bad = [(e, direct[e], det[e]) for e in tuples if direct[e] != det[e]]
        totals[t] = sum(direct.values())
        print("m,t =", (m, t), "tuples =", len(tuples),
              "with ties =", sum(len(set(e)) < 4 for e in tuples),
              "row/det totals =", (totals[t], sum(det.values())), "mismatches =", bad)
        if t == 2:
            print("  binary counts in lexicographic diagonal order:", list(direct.values()))
        if t == 4:
            print("  interior tie (0,1,1,2), row/det:", direct[0,1,1,2], det[0,1,1,2])

    C = strict_chain_counts(cols)
    d = len(C)
    for t, total in totals.items():
        assert sum(comb(t, h) * C[h-1] for h in range(1, t+1)) == total
    slope = sum(Fraction((-1)**(h-1) * n, h) for h, n in enumerate(C, 1))

    # F(t) = sum_h C_h binom(t,h); scale by d! to check every sign in integers.
    scaled, falling = [0] * (d+1), [1]
    for h, n in enumerate(C, 1):
        falling = [a - (h-1)*b for a, b in zip([0]+falling, falling+[0])]
        factor = n * (factorial(d) // factorial(h))
        for j, a in enumerate(falling):
            scaled[j] += factor * a
    assert Fraction(scaled[1], factorial(d)) == slope
    print("m =", m, "C_1 through C_d =", C)
    print("  endpoint slope =", slope,
          "negative coefficients =", [(j, str(Fraction(a, factorial(d))))
                                      for j, a in enumerate(scaled) if a < 0],
          "zero degrees =", [j for j, a in enumerate(scaled) if a == 0])
```
