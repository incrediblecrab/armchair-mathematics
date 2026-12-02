```python
from math import comb, factorial, isqrt
from fractions import Fraction

# U[k][s] = (s!)^2 [z^s] F_k(z). Each Toda step costs one degree.
N, K = 225, 55
U = [[1] + [0]*N, [1]*(N+1)]
sq, w = [], []
for s in range(N+1):
    c = [comb(s, i) for i in range(s+1)]
    sq.append([v*v for v in c])
    w.append([v*(v-(c[i-1] if i else 0)) for i, v in enumerate(c)])

for k in range(1, K):
    prev, cur = U[k-1], U[k]
    new = []
    for s in range(len(cur)-1):
        # Scaled coefficient of F_k(F'_k+zF''_k) - z(F'_k)^2.
        rhs = sum(a*cur[i]*cur[s+1-i] for i, a in enumerate(w[s]))
        # Remove the known terms of F_(k-1) F_(k+1); U[k-1][0]=1.
        new.append(rhs - sum(sq[s][i]*prev[i]*new[s-i] for i in range(1, s+1)))
    U.append(new)

S = 169
assert all(U[2][s] == comb(2*s, s)//(s+1) for s in range(S+1))
P = [[0] + [U[k][s]-U[k-1][s] for k in range(1, K+1)] for s in range(S+1)]
assert all(min(row) >= 0 for row in P)
assert all(sum(P[s]) == factorial(s) for s in range(1, K+1))
assert P[10][1:11] == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]

def coeff(a, b, d):
    assert d-1 <= K
    return sum(P[a][i]*P[b][d-i] for i in range(max(1, d-b), min(a, d-1)+1))

records = []
decreasing = below_factorial = 0
for t in range(5, 13):
    minima = []
    for g in (1, t, 2*t):
        m, n = t*t, t*t+g
        band = []
        for h in range(-8, 7):
            d = 2*t + isqrt(4*n) + h
            A, B = coeff(m-1, n+1, d), coeff(m, n, d)
            assert B > 0
            rec = (Fraction(A, B), t, g, h, m, n, d, A, B)
            band.append(rec)
            below_factorial += (m*A < (n+1)*B)
        records.extend(band)
        decreasing += all(a[0] > b[0] for a, b in zip(band, band[1:]))
        r, _, _, h, *_ = min(band)
        minima.append((g, h, round(float(r), 10)))
    print("t", t, "band minima (g,h,A/B approx)", minima)

r, t, g, h, m, n, d, A, B = min(records)
print("total, negative, zero:", len(records), sum(v[0]<1 for v in records), sum(v[0]==1 for v in records))
print("strictly decreasing bands:", decreasing, "of 24; ratios below factorial advantage:", below_factorial)
print("minimum (t,g,h,m,n,d):", (t,g,h,m,n,d))
print("minimum exact A/B:", r)
print("A:", A)
print("B:", B)
```
