```python
from math import comb
from fractions import Fraction as F
from collections import Counter

n = 12
B = [comb(n, w) for w in range(n + 1)]
# Layer mean of f is odd in z = 6-w, so it is z times a quadratic in z^2.
nodes = (6, 5, 4)
def weights(z):
    row = []
    for a in nodes:
        c = F(z, a)
        for b in nodes:
            if b != a:
                c *= F(z*z - b*b, a*a - b*b)
        row.append(c)
    return row

rows = [weights(6-w) for w in range(7)]
profiles = []
slopes = Counter()
for h0 in range(2):
    for h1 in range(13):
        for h2 in range(67):
            initial = [1-F(2*h, b) for h,b in zip((h0,h1,h2), B)]
            half = [b*(1-sum(c*m for c,m in zip(row,initial)))/2
                    for row,b in zip(rows,B)]
            if any(h.denominator != 1 or not 0 <= h <= b for h,b in zip(half,B)):
                continue
            H = list(map(int,half)) + [B[w]-int(half[12-w]) for w in range(7,13)]
            L = F(sum((12-2*w)*(b-2*h) for w,(b,h) in enumerate(zip(B,H))), 4096)
            slopes[L] += 1
            if L > 0 and L*L > 5:
                profiles.append((H[:6],L))
print("Integral, in-range layer profiles:",sum(slopes.values()))
print("Survivors with L > sqrt(5):",profiles)
```
