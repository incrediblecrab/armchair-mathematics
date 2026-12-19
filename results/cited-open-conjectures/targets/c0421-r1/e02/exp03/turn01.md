```python
from fractions import Fraction
from typing import NamedTuple

import numpy as np
from sympy import primerange


class Result(NamedTuple):
    p: int
    m: int
    e: int
    o: int
    t: int
    survivors: int
    incidences: int
    witness: tuple | None


def survivor_certificate(p, c):
    m = (p - 1) // 2
    # L_r = r! Q_r(c); recover the product of the unscaled Q_r(c).
    prev = curr = factorial = numerator = denominator = 1
    for r in range(1, m):
        v = ((2*r + 1) * (c if r % 2 else 1) * curr - r*r*prev) % p
        factorial = factorial * (r + 1) % p
        numerator = numerator * v % p
        denominator = denominator * factorial % p
        prev, curr = curr, v
    char = pow(c, m, p)
    product = numerator * pow(denominator, -1, p) % p
    assert char == p - 1 and product != 0
    return c, char, product


results = []
first_rows = {}
for p in map(int, primerange(7, 4097)):
    if p % 8 != 7:
        continue
    m = (p - 1) // 2
    squares = {i*i % p for i in range(1, m + 1)}
    cs = np.array([c for c in range(1, p) if c not in squares], dtype=np.int64)
    assert len(cs) == m

    first = np.full((2, m), -1, dtype=np.int32)
    prev = np.ones_like(cs)  # Q_0
    curr = np.ones_like(cs)  # Q_1
    incidences = 0
    for r in range(1, m):
        inv = pow(r + 1, -1, p)
        a = (2*r + 1) * inv % p
        b = -r * inv % p
        nxt = (a * (cs if r % 2 else 1) * curr + b * prev) % p
        zero = nxt == 0
        incidences += int(np.count_nonzero(zero))
        row = first[(r + 1) % 2]
        row[zero & (row < 0)] = r + 1
        prev, curr = curr, nxt

    first_rows[p] = (cs, first)
    even, odd = first >= 0
    e, o, t = (int(np.count_nonzero(mask)) for mask in (even, odd, even & odd))
    remaining = cs[~(even | odd)]
    s = len(remaining)
    assert s == m - e - o + t
    witness = survivor_certificate(p, int(remaining[0])) if s else None
    results.append(Result(p, m, e, o, t, s, incidences, witness))
    if not s:
        print("COUNTEREXAMPLE p, (c, vanishing row):", p,
              [(int(c), min(int(r) for r in pair if r >= 0))
               for c, pair in zip(cs, first.T)])

eligible = [x for x in results if x.e + x.o >= x.m]
print("prime count, first, last:", len(results), results[0].p, results[-1].p)
print("primes with e+o >= m:", len(eligible))
for x in eligible:
    print("eligible:", x, "overlap budget:", x.e + x.o - x.m)
print("primes with raw incidences >= m:", [x.p for x in results if x.incidences >= x.m])
print("totals (m,e,o,t,survivors,incidences):",
      tuple(sum(x[j] for x in results) for j in range(1, 7)))

for label, metric, select in [
    ("maximum (e+o)/m", lambda x: Fraction(x.e + x.o, x.m), max),
    ("minimum survivor fraction", lambda x: Fraction(x.survivors, x.m), min),
    ("maximum raw incidence fraction", lambda x: Fraction(x.incidences, x.m), max),
]:
    value = select(map(metric, results))
    print(label, value, [x for x in results if metric(x) == value])

# For independently chosen hit sets of sizes e,o, expected overlap is e*o/m.
diffs = [x.t*x.m - x.e*x.o for x in results]
expected = sum(Fraction(x.e*x.o, x.m) for x in results)
print("observed overlap below/equal/above independent expectation:",
      sum(d < 0 for d in diffs), sum(d == 0 for d in diffs), sum(d > 0 for d in diffs))
print("total observed overlap:", sum(x.t for x in results),
      "independent expectation (floor to hundredths):", (100 * expected // 1), "/ 100")
print("largest prime:", results[-1])
```
