```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from fractions import Fraction as F
from math import gcd
from hashlib import sha256

# Fit on a prefix plus the period-mean approximation to its tail.
Nmax, M, V, D, Q = 512, 65536, 2**20, 10**6, 10**20
k = np.arange(2, Nmax + 1, dtype=np.int64)
G = np.zeros((len(k), len(k)))
b = np.zeros(len(k))
for start in range(1, M + 1, 1024):
    m = np.arange(start, start + 1024, dtype=np.int64)
    R = (m[:, None] % k).astype(float)
    w = 1.0 / (m * (m + 1))
    G += R.T @ (w[:, None] * R)
    b += R.T @ w
mu = (k - 1) / 2
G += (mu[:, None] * mu + (np.gcd.outer(k, k)**2 - 1) / 12) / (M + 1)
b += mu / (M + 1)

for N in (128, 256, 512):
    a = list(map(int, np.rint(D * np.linalg.solve(G[:N-1, :N-1], b[:N-1]))))
    # Integer differences recover the exact residual numerators for all m <= V.
    assert D + sum(abs(t)*(j+1) for j,t in enumerate(a,2)) < 2**62
    dr = np.full(V, -sum(a), dtype=np.int64)
    for j,t in enumerate(a,2):
        dr[j-1::j] += j*t
    r = D + np.cumsum(dr)
    U = sum((Q*int(x)**2 + (d := D**2*m*(m+1)) - 1)//d for m,x in enumerate(r,1))

    # 12 times the mean of the squared residual numerator; B bounds
    # 12 times its cumulative discrepancy from that mean on ANY interval.
    A12, B12 = 12*D**2, 0
    for j,t in enumerate(a,2):
        A12 -= 12*D*t*(j-1)
        B12 += 12*D*abs(t)*(j-1)*j
        for h,u in enumerate(a,2):
            g = gcd(j,h)
            moment12 = 3*(j-1)*(h-1) + g*g - 1
            A12 += t*u*moment12
            B12 += abs(t*u)*moment12*(j*h//g)
    assert A12 >= 0
    avg_tail = F(A12, 12*D**2*(V+1))
    correction = F(B12, 12*D**2*(V+1)*(V+2))
    E = F(U, Q) + avg_tail + correction
    print("N", N, "prefix units", U, "A12", A12, "B12", B12,
          "E upper in units of 1e-10", -(-E.numerator*10**10//E.denominator),
          "coefficient hash", sha256(",".join(map(str,a)).encode()).hexdigest())
```
