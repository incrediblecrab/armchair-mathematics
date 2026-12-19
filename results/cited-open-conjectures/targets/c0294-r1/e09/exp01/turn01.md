```python
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb
from shutil import which

W = (0, 1, 4, 11, 25, 35, 34)
den = comb(10, 3)**4
rows = []
for ds in combinations_with_replacement(range(11), 4):
    if sum(ds) != 20:
        continue
    p = [1]
    for d in ds:
        h = [comb(d, j) * comb(10-d, 3-j) for j in range(4)]
        q = [0] * (len(p) + 3)
        for i, t in enumerate(p):
            for j, u in enumerate(h):
                q[i+j] += t*u
        p = q
    assert sum(p) == den and sum(i*t for i, t in enumerate(p)) == 6*den
    rows.append((sum(W[abs(i-6)]*t for i, t in enumerate(p)), ds, p))
best = max(row[0] for row in rows)
print("profiles:", len(rows), "denominator:", den)
print("maximizers (numerator, profile, coefficient vector):",
      [row for row in rows if row[0] == best])
E = Fraction(15*best, den)
print("total expectation upper bound:", E, "margin below 40:", 40-E)

from collections import Counter
profiles = Counter()
for xs in combinations_with_replacement(range(-3, 4), 14):
    if sum(xs) == -4:
        cost = sum(W[abs(x)] for x in xs)
        if cost <= 14:
            profiles[cost] += 1
print("admissible residual score multisets by cost:", sorted(profiles.items()))
print("proof checkers:", {s: which(s) for s in ("drat-trim", "gratgen", "lrat-check")})
```
