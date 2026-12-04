```python
from itertools import product
from collections import Counter
import numpy as np

# xi = exp(2 pi i/(3n)), omega = xi^n. Up to a common cube root of
# unity, the branches are q_j = xi^(j+n*k_j), with k_0 = 0.
# Compute product_l (n * FourierCoefficient_l) in Z[xi], exactly.
for n in (3, 9):
    branches = np.array([(0,) + k for k in product(range(3), repeat=n-1)])
    m = 3*n
    a = np.zeros((len(branches), m), dtype=np.int64)
    a[:, 0] = 1
    rows = np.arange(len(a))[:, None]
    cols = np.arange(m)
    for l in range(n):
        b = np.zeros_like(a)
        for j in range(n):
            shift = j*(1-3*l) + n*branches[:, j]
            b += a[rows, (cols-shift[:, None]) % m]
        a = b
    # Reduction by Phi_(3n)(X) = X^(2n) + X^n + 1
    A = a[:, :n] - a[:, 2*n:]
    B = a[:, n:2*n] - a[:, 2*n:]
    assert not A[:, 1:].any() and not B[:, 1:].any()
    x, y = A[:, 0], B[:, 0]
    norms_sq = x*x - x*y + y*y
    print("n =", n, "branches modulo phase =", len(branches),
          "relative norm squared histogram =", sorted(Counter(map(int,norms_sq)).items()))
```
