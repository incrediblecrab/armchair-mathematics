```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, factorial

# Push f(shape) along each Young-lattice edge, starting at the empty shape.
level = {(): 1}
P = [[1]]
for s in range(1, 49):
    nxt = defaultdict(int)
    for shape, f in level.items():
        for j, width in enumerate(shape):
            if j == 0 or shape[j - 1] > width:
                nxt[shape[:j] + (width + 1,) + shape[j + 1:]] += f
        nxt[shape + (1,)] += f
    level = nxt
    row = [0] * (s + 1)
    for shape, f in level.items():
        row[shape[0]] += f * f
    assert sum(row) == factorial(s)
    assert sum(row[:3]) == comb(2 * s, s) // (s + 1)
    P.append(row)
del level, nxt

def coef(a, b, t):
    return sum(P[a][i] * P[b][t - i]
               for i in range(max(1, t - b), min(a, t - 1) + 1))

cases = []
offsets = Counter()
pairs = decreasing = probability_losses = 0
for n in range(18, 48):
    for m in range((n + 1) // 2, n):
        base = [coef(m, n, t) for t in range(m + n + 1)]
        t0 = max(range(len(base)), key=lambda t: (base[t], t))
        ratios = []
        for t in range(t0, min(t0 + 8, m + n - 1) + 1):
            A, B = coef(m - 1, n + 1, t), base[t]
            r = Fraction(A, B)
            cases.append((r, m, n, t, t0, A, B))
            ratios.append(r)
            probability_losses += A * m < B * (n + 1)
        offsets[ratios.index(min(ratios))] += 1
        decreasing += all(a > b for a, b in zip(ratios, ratios[1:]))
        pairs += 1

cases.sort()
r, m, n, t, t0, A, B = cases[0]
print("pairs, coefficients:", pairs, len(cases))
print("ratios below one, equal to one:",
      sum(c[0] < 1 for c in cases), sum(c[0] == 1 for c in cases))
print("minimum (m,n,t), largest mode, offset:", (m, n, t), t0, t - t0)
print("A = [x^t] P_(m-1) P_(n+1):", A)
print("B = [x^t] P_m P_n:", B)
print("A-B:", A - B)
print("A/B:", r, "approximately", float(r))
print("minimum multiplicity:", sum(c[0] == r for c in cases))
print("pair-minimum offsets (smallest in case of tie):", sorted(offsets.items()))
print("pairs with strictly decreasing shoulder ratios:", decreasing)
print("cases with a normalized probability loss:", probability_losses)
```
