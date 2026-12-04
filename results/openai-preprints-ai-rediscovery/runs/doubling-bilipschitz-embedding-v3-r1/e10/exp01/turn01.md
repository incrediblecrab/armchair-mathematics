```python
from itertools import product
from math import comb, sqrt
from collections import Counter
import numpy as np
from scipy.optimize import linear_sum_assignment

# Demands are the antipodal pairs of the Euclidean {0,1} cube, all
# with weight 1/(2^(n-1)*sqrt(n)). A sign chooses the source in each pair.
for n in (3, 5):
    N = 1 << n
    m = N // 2
    reps = np.arange(m)
    H = np.array([[(x ^ y).bit_count() for y in range(N)] for x in range(N)])
    d = np.sqrt(H)
    ball_sources = {tuple(np.flatnonzero(H[x] <= n//2)) for x in range(N)}
    best = -1
    winners = []
    for signs in product((0, 1), repeat=m-1):
        # Reversing all signs preserves transport cost.
        A = np.where(np.array((0,) + signs), N-1-reps, reps)
        B = N-1-A
        C = d[np.ix_(A, B)]
        row, col = linear_sum_assignment(C)
        value = C[row, col].sum() / (m * sqrt(n))
        if value > best + 1e-10:
            best, winners = value, []
        if abs(value-best) < 1e-10:
            winners.append(tuple(sorted(A)))
    predicted = sum(comb(n,k)*sqrt(n-2*k) for k in range(n//2+1))/(m*sqrt(n))
    print("n, max, majority-cut formula, #winning signs incl. reversals, all majority:",
          n, best, predicted, 2*len(winners), all(A in ball_sources for A in winners))
```

