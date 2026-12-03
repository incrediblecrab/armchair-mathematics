```python
from itertools import combinations_with_replacement
from collections import Counter
from math import factorial, prod, comb
import numpy as np

# Vertices 0,1,2 on the left; 3,4,5,6 on the right.
# Reference edge order: the twelve left-to-right edges in row-major
# order, then 0->1. Delete the incidence row of vertex 6.
E = [(i, j) for i in range(3) for j in range(3, 7)] + [(0, 1)]
D = 1 + 6*(4-1)
assert (D, (D+3)//4, 20+D-1) == (19, 5, 38)

# Free edges: 1->3,4,5; 2->3,4,5; and 0->1.
a = np.indices((4,)*7, dtype=np.int16).reshape(7, -1).T
F = np.empty((len(a), 13), dtype=np.int16)
F[:, 4:7], F[:, 8:11], F[:, 12] = a[:, :3], a[:, 3:6], a[:, 6]
F[:, 7] = (F[:, 12] - F[:, 4:7].sum(axis=1)) % 4
F[:, 11] = -F[:, 8:11].sum(axis=1) % 4
F[:, :4] = -(F[:, 4:8] + F[:, 8:12]) % 4
B = np.zeros((7,13), dtype=np.int16)
for e, (u,v) in enumerate(E):
    B[u,e], B[v,e] = -1, 1
assert len(F) == 4**7 and not np.any((F @ B.T) % 4)

# Global reversal fixes the internal arrow to 0->1. Right-side
# permutations sort the four column masks. Swapping vertices 0 and 1
# and globally reversing preserves the internal arrow.
def invol(c):
    return 7 ^ (((c & 1) << 1) | ((c & 2) >> 1) | (c & 4))

def signs(c):
    return np.array([1 - 2*((c[j] >> i) & 1)
                     for i in range(3) for j in range(4)] + [1],
                    dtype=np.int16)

records = []
orbits = orientations = 0
for c in combinations_with_replacement(range(8), 4):
    d = tuple(sorted(invol(t) for t in c))
    if c > d:
        continue
    orbit = (2 * (1 + int(c != d)) * factorial(4)
             // prod(factorial(n) for n in Counter(c).values()))
    orbits += 1
    orientations += orbit
    X = (F * signs(c)) % 4
    Y = X[X.sum(axis=1) == 20]
    assert not np.any(np.all(Y % 2 == 0, axis=1))
    W = np.prod(np.where((Y == 1) | (Y == 2), 3, 1),
                axis=1, dtype=np.int64)
    # Replacing triple e by a double multiplies W by (3-x_e)/3.
    num = (W[:, None] * (3-Y)).sum(axis=0, dtype=np.int64)
    assert np.all(num % 3 == 0)
    for e, val in enumerate(num // 3):
        records.append((int(val), c, e, orbit, int((Y[:, e] < 3).sum())))

assert orientations == 2**13 and len(records) == 13*orbits
print("orientation orbits, labeled orientations, labeled orientation-defects:",
      orbits, orientations, 13*orientations)
print("zero-count labeled orientation-defects:",
      sum(orbit for val,c,e,orbit,h in records if val == 0))
for name, tests in [
    ("all", records),
    ("cross incident to 0 or 1", [r for r in records if r[2] < 8]),
    ("cross incident to 2", [r for r in records if 8 <= r[2] < 12]),
    ("internal", [r for r in records if r[2] == 12]),
]:
    best = min(r[0] for r in tests)
    print(name, "min/max indexed N20:", best, max(r[0] for r in tests),
          "labeled minimizers:", sum(r[3] for r in tests if r[0] == best))

val, c, e, _, h = min(records)
s = signs(c)
arrows = [(u,v) if s[j] == 1 else (v,u) for j,(u,v) in enumerate(E)]
m = [3-int(j == e) for j in range(13)]
print("minimizer column masks:", c, "arrows:", arrows, "multiplicities:", m)
print("admissible flow vectors:", h)

# Independent indexed-term recurrence directly in C_4^6.
dp = np.zeros((21,) + (4,)*6, dtype=np.int64)
dp[(0,)*7] = 1
for (u,v), copies in zip(arrows, m):
    g = tuple(int(i == v) - int(i == u) for i in range(6))
    for _ in range(copies):
        dp[1:] += np.roll(dp[:-1], g, axis=(1,2,3,4,5,6))
assert all(int(dp[k].sum()) == comb(38,k) for k in range(21))
direct = int(dp[(20,) + (0,)*6])
assert direct == val
print("direct indexed coefficient for minimizer:", direct)
X = (F*s) % 4
Y = X[(X.sum(axis=1) == 20) & (X[:,e] < 3)]
if len(Y):
    x = Y[0].tolist()
    print("one 20-sum count vector:", x,
          "indexed choices for this vector:", prod(comb(n,k) for n,k in zip(m,x)))
```
