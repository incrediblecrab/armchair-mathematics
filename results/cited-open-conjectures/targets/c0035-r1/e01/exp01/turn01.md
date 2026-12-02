```python
from itertools import permutations
import numpy as np
import sympy as sp

lam, nu, mu = (5,5,5,5), (11,10,8,6), (15,10,10,10)
rho = (4,3,2,1)
terms = {t: [] for t in range(1, 27)}

# In Steinberg's formula a sign flip costs at least 2(5t+1) > 10t
# in coordinate sum. The ordinary lambda alternant cancels the six
# e_i-e_j denominator factors, since lambda has four equal coordinates.
for p in permutations(range(4)):
    sign = (-1)**sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4))
    for t in terms:
        q = tuple(t*(lam[i] + nu[p[i]] - mu[i]) + rho[p[i]] - rho[i]
                  for i in range(4))
        if min(q) >= 0:
            terms[t].append((sign, q))

# The remaining partition function counts nonnegative edge counts on
# four labeled vertices with degrees q; a loop contributes degree two.
M = max(max(q) for row in terms.values() for _, q in row)
tri = np.zeros((M+1, M+1, M+1), dtype=np.int64)
tri[::2, ::2, ::2] = 1  # loops only
# Add the three non-loop edge types on vertices 2,3,4.
# Each entry is <= (M+1)^3: the three non-loop counts determine the loops.
assert (M+1)**3 < 2**63
for i in range(1, M+1):
    tri[i, 1:, :] += tri[i-1, :-1, :]
for i in range(1, M+1):
    tri[i, :, 1:] += tri[i-1, :, :-1]
for i in range(1, M+1):
    tri[:, i, 1:] += tri[:, i-1, :-1]

def partitions(q):
    a, b, c, d = q
    return sum(int(tri[b-u, c-v, d-w])
               for u in range(min(a, b)+1)
               for v in range(min(a-u, c)+1)
               for w in range((a-u-v) % 2, min(a-u-v, d)+1, 2))

values = {}
for t, row in terms.items():
    positive = sum(partitions(q) for sign, q in row if sign == 1)
    negative = sum(partitions(q) for sign, q in row if sign == -1)
    values[t] = positive - negative
    if t in (1, 3):
        print(f"t={t}: {positive} - {negative} = {values[t]}")

# The paper gives period dividing 2. The BZ polytope has 16 coordinates
# and four independent weight equalities, hence degree at most 12.
# Thirteen exact evaluations per parity therefore certify each polynomial.
x = sp.symbols("t")
for label, start in [("odd", 1), ("even", 2)]:
    points = [(t, values[t]) for t in range(start, 27, 2)]
    f = sp.expand(sp.interpolate(points[:4], x))
    assert len(points) == 13 and all(f.subs(x, t) == y for t, y in points)
    print(label, "values:", [y for _, y in points])
    print(label, "constituent:", sp.factor(f), "; linear coefficient:", f.coeff(x, 1))
```
