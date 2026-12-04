```python
from itertools import product
from math import comb
from collections import Counter
import numpy as np

q = 3
V = list(product(range(2), repeat=3))
h = [2 if sum(v) % 2 == 0 else 1 for v in V]
B = [(i, i*i, i+1) for i in range(8)]
U = [(1, i, 3*(i//2)) for i in range(8)]
W = [(0, 1, 3*(i%3)) for i in range(8)]
caps = [(q+1+int(i in (0, 7)), q-1, q-1) for i in range(8)]

# Independent full indexed count, without restricting the fiber totals.
L = sum(map(sum, caps))
assert comb(L, L//2) < 2**63
dp = np.zeros((12*q+1,) + (3*q,)*3 + (q,)*3, dtype=np.int64)
dp[(0,)*7] = 1
used = 0
for i, v in enumerate(V):
    for direction, cap in zip(((0,0,0), U[i], W[i]), caps[i]):
        g = v + tuple((b+d) % q for b, d in zip(B[i], direction))
        for _ in range(cap):
            used += 1
            r = min(used, 12*q)
            dp[1:r+1] += np.roll(dp[:r], shift=g, axis=(1,2,3,4,5,6))
assert all(int(dp[r].sum()) == comb(L, r) for r in range(12*q+1))
print("q, length, N_3q, N_12q:", q, L,
      int(dp[(3*q,)+(0,)*6]), int(dp[(12*q,)+(0,)*6]))

# Count the assignments in a single generating-transversal template.
# U_000 and W_001 already span the height-difference subgroup at q=3.
residues = Counter()
indexed_zero = 0
for a in product(range(q), repeat=8):
    height = [0]*3
    weight = 1
    for i, t in enumerate(h):
        fixed = q-1 if t == 2 else 0
        y, z = (fixed, a[i]) if i == 1 else (a[i], fixed)
        x = t*q-y-z
        assert all(0 <= k <= m for k, m in zip((x,y,z), caps[i]))
        for d in range(3):
            height[d] += t*q*B[i][d]+y*U[i][d]+z*W[i][d]
        weight *= comb(caps[i][0], x)*comb(q-1, y)*comb(q-1, z)
    key = tuple(s % q for s in height)
    residues[key] += 1
    if not any(key):
        indexed_zero += weight
assert len(residues) == 9 and set(residues.values()) == {q**8//9}
assert 0 < indexed_zero <= int(dp[(12*q,)+(0,)*6])
print("template: reachable heights, assignments per height, indexed zero sums:",
      len(residues), residues[(0,0,0)], indexed_zero)
```
