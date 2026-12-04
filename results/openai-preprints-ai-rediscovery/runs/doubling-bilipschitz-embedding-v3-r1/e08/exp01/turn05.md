```python
from fractions import Fraction as F
from itertools import combinations
from math import comb

# Exact dual certificate against every vector polynomial of degree <= d,
# with no restriction on its output dimension. All chart points have at
# most two nonzero base-q digits. The underlying Hilbert metric is on a line.
def certificate(d, q, ell):
    assert d >= 2 and q >= 3 and ell >= 1
    N = q**ell
    s = F(1, N)
    z = [0] + [q**j for j in range(d - 1)]

    eps, eps2 = F(1, q-1), F(1, q*q-1)
    scale = (1-eps)**2 / (1+eps2)
    L = (1+eps)**2 / ((1-eps2)*scale)
    cloud = [(x + e*s, scale*(x*x + e*s*s)) for x in z for e in (0, 1)]
    for (u, h), (v, k) in combinations(cloud, 2):
        assert 0 < abs(h-k) <= (u-v)**2 <= L*abs(h-k)

    # mu[k] = average of (t/N)^k, t = 0,...,N-1. Telescoping
    # (x+s)^(k+1)-x^(k+1) computes it without enumerating N terms.
    mu = []
    for k in range(d):
        mu.append((F(1) - sum(comb(k+1,j)*s**(k-j)*mu[j]
                               for j in range(k))) / (k+1))

    # Average each Lagrange cardinal polynomial on the same grid.
    w = []
    for i, x in enumerate(z):
        p, den = [1], 1
        for j, y in enumerate(z):
            if j != i:
                p = [a-y*b for a, b in zip([0]+p, p+[0])]
                den *= x-y
        w.append(sum(c*m for c, m in zip(p, mu)) / den)

    # P(1)-P(0) = sum_i w[i]*(P(z[i]+s)-P(z[i]))/s.
    for k in range(d+1):
        assert sum(b*((x+s)**k - x**k)/s for x, b in zip(z, w)) == int(k != 0)

    variation = sum(map(abs, w))
    assert variation <= F(q, q-2)
    # Large original distance is scale; every short distance is scale*s^2.
    # Thus any such polynomial with distortion T satisfies T >= N/variation.
    return L, N/variation, F(N*(q-2), q)

for d, ell in [(2, 1), (3, 2), (7, 2), (16, 3), (24, 4)]:
    L, exact_lower, common_lower = certificate(d, 1024, ell)
    assert L < F(101, 100) and exact_lower >= common_lower
    print(f"{2*d} points, degree <= {d}, chart L < 1.01, "
          f"certified polynomial distortion >= {common_lower}")
```
