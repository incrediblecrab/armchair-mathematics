```python
from fractions import Fraction as Q
from math import comb, lcm
import numpy as np

N = 30
D = lcm(*range(1, 3*N - 3))
tested = positive = 0
min_H = min_ratio = None
by_a = {}
small_certificate = []

for m in range(1, N):
    # Threshold ideals are padded strict partitions (i,j,h).
    # Three prefix sums add up counts at every coordinatewise predecessor.
    i, j, h = np.ogrid[m:N+1, :N, :N-1]
    valid = ((j == 0) | (i > j)) & ((h == 0) | (j > h))
    chains = np.zeros(valid.shape, dtype=object)
    chains[0, 0, 0] = 1
    scaled_H = np.zeros_like(chains)
    for s in range(1, 3*N - 3 - m + 1):
        nxt = chains.cumsum(0).cumsum(1).cumsum(2) - chains
        nxt[~valid] = 0
        chains = nxt
        scaled_H += ((1 if s % 2 else -1) * (D // s)) * chains
        if m == 1 and s <= 5:
            small_certificate.append(int(chains[3-m, 2, 1]))

    for a in range(m+1, N+1):
        if a < 3:
            continue
        K = Q(2, a*(a-1)*(a-2))
        for b in range(max(2, m), a):
            for c in range(1, b):
                H = Q(int(scaled_H[a-m, b, c]), D)
                k = max(c-m+1, 0)
                predicted = K * (
                    1 + Q((c+1)*(a-c-4), 2*comb(a+c, c))
                      + Q(k*(a-2)*(a-b-2), 2*comb(a+b, b))
                )
                shape = (a,b,c,m)
                if H != predicted or H <= 0:
                    print("Exceptional (a,b,c,m):", shape,
                          "chain H:", H, "formula:", predicted)
                    raise SystemExit
                tested += 1
                positive += H > 0
                ratio = H / K
                if min_H is None or H < min_H[0]:
                    min_H = (H, shape)
                if min_ratio is None or ratio < min_ratio[0]:
                    min_ratio = (ratio, shape)
                if a not in by_a or ratio < by_a[a][0]:
                    by_a[a] = (ratio, [(b,c,m)])
                elif ratio == by_a[a][0]:
                    by_a[a][1].append((b,c,m))

print("All shapes with 1 <= c < b < a <=", N, "and 1 <= m <= b")
print("Tested:", tested, "positive:", positive, "formula mismatches: 0")
print("Small certificate, (3,2,1)/(1), C_1,...,C_5:", small_certificate)
print("Minimum H:", min_H, "minimum H/K:", min_ratio)
sharp = [
    a for a, (r, minimizers) in sorted(by_a.items())
    if r == 1 - Q(a*a+2, 2*comb(2*a-1, a-1))
    and minimizers == [(a-1, a-2, 1)]
]
print("Fixed-a minimum H/K = 1-(a^2+2)/(2*binom(2a-1,a-1)),"
      " uniquely at (b,c,m)=(a-1,a-2,1), for a =", sharp)
```
