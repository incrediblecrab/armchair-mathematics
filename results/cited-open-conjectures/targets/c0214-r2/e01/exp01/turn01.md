```python
from itertools import combinations
from math import factorial
from fractions import Fraction
import numpy as np

tails = [(a, b, c) for c, b, a in combinations(range(2, 9), 3)]
targets = [(L, *tail) for L in range(10, 51) for tail in tails]
index = tuple(np.array(col) for col in zip(*targets))
N = max(map(sum, targets))

# A sublevel set is a shifted order ideal, encoded by four row lengths.
u, v, w, x = np.ogrid[:51, :9, :8, :7]
valid = ((v == 0) | (u > v)) & ((w == 0) | (v > w)) & ((x == 0) | (w > x))
state = np.zeros(valid.shape + (2,), dtype=object)
state[0, 0, 0, 0, 0] = 1  # straight counts
state[2, 0, 0, 0, 1] = 1  # direct skew counts, starting at mu
F, G = [], []
for q in range(N + 2):
    vals = state[index]
    F.append(vals[:, 0])
    G.append(vals[:, 1])
    if q >= 2:
        assert np.array_equal(G[q], F[q] - 2*F[q-1] + F[q-2])
    if q < N + 1:
        for axis in range(4):
            state = state.cumsum(axis=axis)
        state[~valid] = 0

# Two backward differences send binom(t,k) to binom(t-2,k-2).
# falling[j] stores the monomial coefficients of j! * binom(t-2,j).
falling = [[1]]
for j in range(N - 2):
    p = falling[-1]
    falling.append([a - (j+2)*b for a, b in zip([0]+p, p+[0])])
fac = [factorial(i) for i in range(N+1)]

linear = {}
neg = []
signs = [0, 0, 0]  # negative, zero, positive, excluding constants
for h, shape in enumerate(targets):
    n = sum(shape)
    m = n - 2
    row = [F[q][h] for q in range(n+1)]
    coeff = [0]*(m+1)  # scaled by m!
    for k in range(n+1):
        if k >= 2:
            j = k-2
            weight = row[0] * (fac[m] // fac[j])
            for d, z in enumerate(falling[j]):
                coeff[d] += weight*z
        row = [b-a for a, b in zip(row, row[1:])]

    assert coeff[0] == G[0][h] == 0 and sum(coeff) == fac[m] and coeff[m] > 0
    holdout = 0
    for z in reversed(coeff):
        holdout = holdout*(n+1) + z
    assert holdout == fac[m]*G[n+1][h]
    linear[shape] = Fraction(coeff[1], fac[m])
    for d, z in enumerate(coeff[1:], 1):
        signs[1 + int(z > 0) - int(z < 0)] += 1
        if z < 0:
            neg.append((m, shape, d, Fraction(z, fac[m])))

print("shapes:", len(targets), "skew degree range:", (min(map(sum, targets))-2, N-2))
print("nonconstant coefficient counts (negative, zero, positive):", signs)
print("negative shapes:", len({s for m,s,d,c in neg}), "first negatives by size:", sorted(neg)[:5])
for L in (10, 20, 30, 40, 50):
    subset = [(v,s) for s,v in linear.items() if s[0] == L]
    print("L =", L, "linear min and max (coefficient, shape):", min(subset), max(subset))
steps = [linear[L+1,*tail] - linear[L,*tail] for tail in tails for L in range(10,50)]
print("linear changes as L increases (down, equal, up):",
      sum(v<0 for v in steps), sum(v==0 for v in steps), sum(v>0 for v in steps))
```
