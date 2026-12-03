```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from math import lcm

# Certify how much improvement is still possible at each fixed N.
# A finite y orthogonal to every column m % k gives, for EVERY fit,
# E >= (sum y_m)^2 / sum(m*(m+1)*y_m^2), by Cauchy-Schwarz.
M, Nmax, Q = 65536, 512, 10**16
K = np.arange(2, Nmax + 1, dtype=np.int64)
G = np.zeros((len(K), len(K)))
b = np.zeros(len(K))
for start in range(1, M + 1, 1024):
    m = np.arange(start, start + 1024, dtype=np.int64)
    R = (m[:, None] % K).astype(float)
    w = 1.0 / (m * (m + 1))
    G += R.T @ (w[:, None] * R)
    b += R.T @ w

for N in (128, 256, 512):
    k = K[:N-1]
    a = np.linalg.solve(G[:N-1, :N-1], b[:N-1])
    y = np.empty(M, dtype=np.int64)
    H = np.zeros(N-1, dtype=np.int64)
    for start in range(1, M + 1, 1024):
        m = np.arange(start, start + 1024, dtype=np.int64)
        R = m[:, None] % k
        t = np.rint(Q * (1.0 - R @ a) / (m * (m + 1))).astype(np.int64)
        y[start-1:start+1023] = t
        H += R.T @ t
    assert N * sum(abs(int(t)) for t in y) < 2**63

    # Repair rounding and solver errors exactly. For j >= 2 the row
    # combination e_j - e_{j-1} - e_1 pairs with column k as -k*[k|j].
    L = lcm(*range(2, N+1))
    v, d = [0]*(N+1), [0]*(N+1)
    for j in range(N, 1, -1):
        v[j] = int(H[j-2])*(L//j) - sum(v[2*j::j])
        d[j] += v[j]
        d[j-1] -= v[j]
        d[1] -= v[j]
    assert all(L*int(H[j-2]) + sum((m % j)*d[m] for m in range(1,N+1)) == 0
               for j in range(2,N+1))

    # Integer dual vector is L*y + d, extending d by zeros after N.
    S = L*sum(map(int,y)) + sum(d)
    Z = L*L*sum(m*(m+1)*int(t)**2 for m,t in enumerate(y,1))
    Z += sum(m*(m+1)*d[m]*(2*L*int(y[m-1])+d[m]) for m in range(1,N+1))
    assert S != 0 and Z > 0
    print("N =", N, "certified lower bound for every fit, units of 1e-10:",
          S*S*10**10//Z)
```
