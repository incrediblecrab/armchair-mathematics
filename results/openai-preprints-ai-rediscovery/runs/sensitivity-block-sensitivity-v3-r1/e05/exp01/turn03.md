```python
import numpy as np
from fractions import Fraction
from collections import Counter
from math import lcm
from scipy.optimize import linprog

R = np.load("syndrome_rank5_representatives.npy", allow_pickle=False)
assert len(R) == 1372
x = np.arange(32)
hist = Counter()
exceptions = []
for m in map(int, R):
    g = (m >> x) & 1
    B = (g[x[:, None] ^ x[None, 1:]] != g[:, None]).astype(int)
    active = B.any(axis=0)
    if not active.any():
        hist[Fraction(0)] += 1
        continue
    B = B[:, active]
    c = 1 + g[1:][active]
    res = linprog(np.ones(32), A_ub=-B.T, b_ub=-c, method="highs")
    assert res.success
    d = [Fraction(float(t)).limit_denominator(1000000) for t in res.x]
    den = lcm(*(v.denominator for v in d))
    w = [int(v * den) for v in d]
    # Check with unbounded Python integers; solver optimality is not needed.
    assert min(w) >= 0
    assert all(sum(w[i] for i in np.flatnonzero(col)) >= den*int(cost)
               for col, cost in zip(B.T, c))
    k = Fraction(sum(w), 2*den)
    hist[k] += 1
    if k > 2:
        exceptions.append((k, hex(m)))
print("worst ten certified factors:", [(str(k),hist[k]) for k in sorted(hist,reverse=True)[:10]])
print("above two:",len(exceptions),sorted(exceptions,reverse=True)[:30])
```
