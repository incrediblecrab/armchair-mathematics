```python
import itertools
from collections import Counter
import numpy as np

V = np.array([[(v >> i) & 1 for i in range(4)] for v in range(16)], dtype=np.int16)
F = [0, 1, 2, 3, 4, 5]
P = [set() for _ in range(13)]
for z in itertools.product(range(3), repeat=6):
    P[sum(z)].add(tuple((np.array(z) @ V[F]) % 3))
print("packet sumset sizes, j=0..12:", [len(p) for p in P])

# On the five affine basis vertices the lifts can be normalized to zero:
# subtract 3 times an affine function of v using an invertible affine map of C9^4.
B = [0, 1, 2, 4, 8]
U = [v for v in range(16) if v not in B]
H = ((np.arange(3**11)[:, None] // (3**np.arange(11))) % 3).astype(np.int16)
R = np.zeros((len(H), 16), dtype=np.int16)
R[:, U] = H
R[:, B[1:]] = -(H @ V[U]) % 3
R[:, 0] = -R.sum(axis=1) % 3
s = R.sum(axis=1)
C = R @ V
assert np.all(C % 3 == 0) and np.all(s % 3 == 0)
C //= 3

# Whenever P_j fills all 27 possibilities in the first three coordinates,
# a single scalar equality certifies a hit, regardless of the other lifts.
constraints = []
for t in (36, 9):
    J = (t-s)//3
    good = np.isin(J, [j for j in range(13) if len(P[j]) == 27])
    ix = np.flatnonzero(good)
    print("full-packet residue rows:", t, dict(sorted(Counter(J[ix]).items())))
    constraints.extend((int(i), t, int(J[i])) for i in ix)
constraints.sort()
alive = np.arange(len(H))
used = []
for i, t, j in constraints:
    hit = (H[alive] @ H[i] + C[i, 3]) % 3 == 0
    if np.any(hit):
        alive = alive[~hit]
        used.append((i, t, j, len(alive)))
    if not len(alive):
        break
print("fourth-coordinate lifts left:", len(alive), "of", len(H))
print("effective cuts:", len(used))
if len(used) <= 100:
    print("(base-3 free-residue index, t, j, survivors):", used)
else:
    print("first and last effective cuts:", used[:5], used[-5:])
print("first surviving indices:", alive[:20].tolist())
```
