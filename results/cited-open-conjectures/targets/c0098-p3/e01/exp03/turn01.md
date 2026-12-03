```python
from collections import Counter
from itertools import combinations
from math import isqrt

cases = 0
for p in range(7, 152, 6):
    if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        continue
    h = (p - 1) // 6
    H = {pow(t, 6, p) for t in range(1, p)}
    K = {pow(t, 3, p) for t in range(1, p)}
    inv = [0] + [pow(t, -1, p) for t in range(1, p)]

    def direction(x, y, z):
        x, y, z = x % p, y % p, z % p
        scale = inv[x or y or z]
        assert scale != 0
        return (x * scale % p, y * scale % p, z * scale % p)

    histogram = Counter()
    for lam in range(p):
        S = {(0, 0, 0)}
        for t in K:
            s = 0 if t in H else lam
            S.update(((0, 0, t), (t, 0, t), (s * t % p, t, t)))
        # The three nonzero witness vectors, as rows, have determinant 1.
        assert len(S) == p
        assert {(0, 0, 0), (0, 0, 1), (1, 0, 1), (0, 1, 1)} <= S

        actual = {
            direction(x-u, y-v, z-w)
            for (x, y, z), (u, v, w) in combinations(S, 2)
        }
        radial = {direction(x, y, 1) for x, y in ((0, 0), (1, 0), (0, 1), (lam, 1))}
        lower = {direction(1, 0, 1-r) for r in K}
        upper = {direction(lam, 1-r, 1-r) for r in K-H} if lam else set()
        mixed = {direction(a-s*r, -r, 1-r) for r in K for a in (0, 1) for s in (0, lam)}
        model = radial | lower | upper | mixed
        expected = p + 2 if not lam else 11*h + (2 if pow(lam, 2*h, p) == 1 else 4)
        if actual != model or len(actual) != expected:
            print("Mismatch:", p, lam, "points:", sorted(S), "directions:", sorted(actual))
            print("Missing from model:", sorted(actual-model), "spurious:", sorted(model-actual))
            raise AssertionError((len(actual), expected))
        if (p, lam) == (7, 0):
            print("Smallest unshifted example:", sorted(S), "directions:", sorted(actual))
        histogram[len(actual)] += 1
        cases += 1
    print(f"p={p}: direction count -> number of shifts: {dict(sorted(histogram.items()))}")
print("Parameter pairs checked:", cases)
```
