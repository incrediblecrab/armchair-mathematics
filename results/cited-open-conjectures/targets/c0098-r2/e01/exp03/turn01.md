```python
from itertools import combinations
from math import isqrt

O = (0, 0, 0)
e1, e2, e3 = axes = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
primes = [p for p in range(7, 500, 3)
          if all(p % k for k in range(2, isqrt(p) + 1))]
cases = 0

for p in primes:
    h = (p - 1) // 3
    H = {pow(t, 3, p) for t in range(1, p)}
    inv = [0] + [pow(t, -1, p) for t in range(1, p)]
    assert len(H) == h

    def direction(a, b):
        x, y, z = ((v - u) % p for u, v in zip(a, b))
        scale = inv[x or y or z]
        assert scale
        return (x * scale % p, y * scale % p, z * scale % p)

    # These p-1 points occur both before and after every replacement.
    core = ([O] + [(t, 0, 0) for t in sorted(H)]
            + [(0, t, 0) for t in sorted(H)]
            + [(0, 0, t) for t in sorted(H - {1})])
    assert len(set(core)) == p - 1 and e1 in core and e2 in core
    fixed = {direction(a, b) for a, b in combinations(core, 2)}

    def complete(t):
        point = (0, 0, t)
        assert point not in core
        return fixed | {direction(a, point) for a in core}

    baseline = complete(1)
    assert len(baseline) == p + 2
    for g in sorted(set(range(1, p)) - H):
        D = complete(g)
        # With O as origin, e1, e2, g*e3 have determinant g != 0.
        assert g % p and set(axes) <= D
        R12 = {-y % p for x, y, z in D if x and y and not z}
        R13 = {-z % p for x, y, z in D if x and z and not y}
        R23 = {-z % p for x, y, z in D if y and z and not x}
        gH = {g * t % p for t in H}
        assert R12 == H and R13 == R23 == H | gH and H.isdisjoint(gH)
        assert len(D) == 3 + len(R12) + len(R13) + len(R23) == 5*h + 3
        assert baseline <= D and len(D - baseline) == 2*h
        gap = len(D) - (p + 1)
        assert gap == 2*h + 1
        cases += 1
        if p == 7 and g == 2:
            print("Smallest certificate: p, g, A, normalized directions:",
                  p, g, sorted(core + [(0, 0, g)]), sorted(D))
        if p in (7, 13, 31, 97, 499) and g == min(gH | (set(range(1, p)) - H)):
            print("p, h, g, q12, q13, q23, baseline, d, gap:",
                  p, h, g, len(R12), len(R13), len(R23), len(baseline), len(D), gap)

print("Verified all nonzero g outside H:", cases,
      "replacements across", len(primes), "eligible primes through", primes[-1])
```
