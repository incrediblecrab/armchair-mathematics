```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from fractions import Fraction

M, D, Q = 32768, 10**6, 10**16
m = np.arange(1, M + 1, dtype=np.int64)
k = np.arange(2, 65, dtype=np.int64)
R = m[:, None] % k
w = 1.0 / (m * (m + 1))
G = R.T @ (w[:, None] * R)
b = R.T @ w

for N in (8, 16, 32, 64):
    n = N - 1
    # Fit c_k/k, then certify the rounded fit independently of the solver.
    a = [int(x) for x in np.rint(D * np.linalg.solve(G[:n, :n], b[:n]))]
    assert D + sum(abs(v) * (j - 1) for j, v in enumerate(a, 2)) < 2**63
    r = D - R[:, :n] @ np.array(a, dtype=np.int64)
    units = 0
    for j, x in enumerate(r, 1):
        den = D**2 * j * (j + 1)
        units += (Q * int(x)**2 + den - 1) // den
    lo = D - sum(max(v, 0) * (j - 1) for j, v in enumerate(a, 2))
    hi = D + sum(max(-v, 0) * (j - 1) for j, v in enumerate(a, 2))
    tail = Fraction(max(lo**2, hi**2), D**2 * (M + 1))
    bound = Fraction(units, Q) + tail
    print("N =", N, "prefix units =", units, "tail bound =", tail,
          "E <=", Fraction(-(-bound >> 0), 1) if False else
          Fraction((bound.numerator * 10**8 + bound.denominator - 1)
                   // bound.denominator, 10**8))
    if N == 32:
        print("D*c_k/k for k=2,...,32:", a)
```
