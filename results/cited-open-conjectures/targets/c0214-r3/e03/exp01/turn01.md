```python
from itertools import accumulate, product
from math import comb, factorial
from fractions import Fraction
from collections import Counter

def diagram(parts):
    return {(i, j) for i, n in enumerate(parts, 1) for j in range(i, i + n)}

def shape(w):
    h = 1 + w.count("N")
    path = [(h, h), (h, h + 1)]
    for step in w:
        i, j = path[-1]
        path.append((i - (step == "N"), j + (step == "E")))
    leaf = (h + 1, h + 1)
    cells = set(path) | {leaf}
    rows = [[j for r, j in cells if r == i] for i in range(1, h + 2)]
    lam = tuple(max(row) - i + 1 for i, row in enumerate(rows, 1))
    mu = tuple(n for i, row in enumerate(rows, 1) if (n := min(row) - i))
    assert all(x > y for p in (lam, mu) for x, y in zip(p, p[1:]))
    assert diagram(mu) <= diagram(lam) and diagram(lam) - diagram(mu) == cells
    edges = {(p, q) for i, j in cells for p in [(i, j)]
             for q in [(i + 1, j), (i, j + 1)] if q in cells}
    expected = {tuple(sorted((p, q))) for p, q in zip(path, path[1:])}
    assert edges == expected | {(path[1], leaf)}
    return lam, mu

def count(w, t):
    v = [(s + 1) * (t - s) for s in range(t)]
    for step in w:
        v = list(accumulate(v)) if step == "E" else list(accumulate(reversed(v)))[::-1]
    return sum(v)

# Coefficients of t(t-1)...(t-k+1), in ascending power order.
fall = [[1]]
for k in range(39):
    p = fall[-1]
    fall.append([a - k*b for a, b in zip([0] + p, p + [0])])

stats = Counter()
wide = []
first_hit = None
for runs in product((1, 3, 6), repeat=6):
    w = "".join(step * n for step, n in zip("ENENEN", runs))
    lam, mu = shape(w)
    D = len(w) + 3
    vals = [count(w, t) for t in range(D + 2)]
    row, diffs = vals[:D + 1], []
    while row:
        diffs.append(row[0])
        row = [y - x for x, y in zip(row, row[1:])]
    assert sum(c * comb(D + 1, k) for k, c in enumerate(diffs)) == vals[D + 1]

    den = factorial(D)
    coeff = [0] * (D + 1)  # monomial coefficients scaled by D!
    for k, c in enumerate(diffs):
        scale = c * (den // factorial(k))
        for j, a in enumerate(fall[k]):
            coeff[j] += scale * a
    linear = sum((Fraction((-1)**(k-1) * diffs[k], k) for k in range(1, D + 1)), Fraction())
    assert coeff[0] == 0 and linear == Fraction(coeff[1], den)
    E, N = w.count("E"), w.count("N")
    assert linear == Fraction(2 * factorial(E + 1) * factorial(N + 1), den)

    group = "width>9" if lam[0] > 9 else "width<=9"
    stats[group, "shapes"] += 1
    for j in range(1, D + 1):
        a = coeff[j]
        stats[group, "positive" if a > 0 else "negative" if a < 0 else "zero"] += 1
        if a < 0 and first_hit is None:
            first_hit = (runs, lam, mu, j, Fraction(a, den), diffs)
    if lam[0] > 9:
        wide.append((linear, runs, lam[0]))
    if runs == (3, 1, 1, 1, 1, 1):
        print("width-10 example: runs, lambda, mu, differences from k=0, linear")
        print(runs, lam, mu, diffs, linear)

for group in ("width>9", "width<=9"):
    print(group, {s: stats[group, s] for s in ("shapes", "positive", "zero", "negative")})
print("wide linear minimum (coefficient, runs, width):", min(wide))
print("wide linear maximum (coefficient, runs, width):", max(wide))
print("first negative certificate:", first_hit)
```
