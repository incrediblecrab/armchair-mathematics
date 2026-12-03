```python
from itertools import product
from fractions import Fraction
import numpy as np

# Coordinates in eighths. Each atom is a 1/4-side cube.
cells = list(product(range(4), repeat=5))
coverage = np.zeros((len(cells), 5), dtype=int)
endpoints = set()
objective = Fraction(0)
for i in range(5):
    for t in product(range(4), repeat=4):
        p = list(2*u+1 for u in t)
        for e in (0, 8):
            endpoints.add(tuple(p[:i] + [e] + p[i:]))
        for s in range(4):
            atom = t[:i] + (s,) + t[i:]
            index = sum(u * 4**(4-j) for j,u in enumerate(atom))
            coverage[index,i] += 1
        objective += Fraction(1, 4**4)
cost = Fraction(int(coverage.max(axis=1).sum()), 4**5)
assert coverage.min() == coverage.max() == 1
print("objective, cost, optimality upper bound:", objective, cost, 5*cost)
X = np.array(sorted(endpoints), dtype=int)
def d2(x):
    return ((X-x)**2).sum(axis=1)
# One representative per orbit of face permutations and coordinate reflections.
reps = [np.array([0] + [1]*k + [3]*(4-k)) for k in range(5)]
delta2 = min(int(d[d>0].min()) for x in reps for d in [d2(x)])
counts = [int((d2(x) < 4*delta2).sum()) for x in reps]
print("endpoints, minimum squared separation (eighths), counts at r=2*sep:",
      len(X), delta2, counts)
print("intrinsic doubling lower bound from singleton half-balls:", max(counts))
```
