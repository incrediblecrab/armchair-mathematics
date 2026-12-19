```python
from itertools import combinations, product
from math import isqrt, lcm
from fractions import Fraction as Q

W = tuple(product((-2, 0, 1), (-1, 0, 2)))
qs = [Q(m, 32) for m in range(17, 32)] + [1 - Q(1, 2**m) for m in range(6, 17)]
signs = [(1,) + t for t in product((-1, 1), repeat=5)]
H = 10**18
den_F = 32 * H
target = 60 * H  # (15/8) * den_F
assert len(set(qs)) == 26 and len(signs) == 32

def term_bounds(squares, D, q):
    p, v = q.numerator, q.denominator
    den = v * D
    a, b, c = p*v, (v-p)*v, p*(v-p)
    floors = []
    for X2, Y2, Z2 in squares:
        N = H**2 * (a*X2 + b*Y2 + c*Z2)
        k = isqrt(N) // den
        assert (k*den)**2 <= N < ((k+1)*den)**2
        floors.append(k)
    return floors

rows = []
for j in range(2, 8):
    t = 2**j
    for ws in combinations(W, 6):
        ds = [t*t + x*x + y*y for x, y in ws]
        D = lcm(*ds)
        axes = [tuple((D//d)*v for v in (t*t-x*x-y*y, 2*t*x, 2*t*y))
                for (x, y), d in zip(ws, ds)]
        assert all(sum(u*u for u in axis) == D*D for axis in axes)
        columns = list(zip(*axes))
        squares = [tuple(sum(e*u for e, u in zip(s, col))**2 for col in columns)
                   for s in signs]
        for q in qs:
            floors = term_bounds(squares, D, q)
            lo = sum(floors)
            rows.append((lo, j, q, ws))
            if lo > target:
                print("Crossing certificate:", j, q, ws, "32 lower numerators:", floors)
                break
        if rows[-1][0] > target:
            break
    if rows[-1][0] > target:
        break

# For each row: lo/den_F <= F < (lo+32)/den_F.
below = sum(lo+32 <= target for lo, *_ in rows)
above = sum(lo > target for lo, *_ in rows)
print("tested, certified below, certified above, unresolved:",
      len(rows), below, above, len(rows)-below-above)
if not above:
    assert len(rows) == 84*6*26
rows.sort(reverse=True)
lo, j, q, ws = rows[0]
print("best lower-bound configuration: j, q, six w =", j, q, ws)
print("global max F in [L,U):", Q(lo, den_F), Q(lo+32, den_F))
print("global max common score in [L,U):",
      Q(1,2)+Q(lo,12*den_F), Q(1,2)+Q(lo+32,12*den_F))
print("21/32 minus global max score strictly greater than:", Q(target-lo-32,12*den_F))
if len(rows) > 1:
    print("best lower exceeds all other uppers by at least:",
          Q(lo-rows[1][0]-32, den_F))
print("j, maximizing candidate q, max F enclosure numerators (denominator", den_F, ")")
for j in range(2, 8):
    group = [row for row in rows if row[1] == j]
    if group:
        k, _, q, _ = max(group)
        print(j, q, k, k+32)
```
