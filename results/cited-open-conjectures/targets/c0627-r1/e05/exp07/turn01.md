```python
from itertools import product, combinations
from collections import Counter
import numpy as np

def bits(x, d):
    return tuple((x >> i) & 1 for i in reversed(range(d)))

V = np.array([bits(i, 2) + bits(j, 2)
              for i in range(4) for j in range(4) if i != j], dtype=np.int16)
P = np.array(list(product(range(3), repeat=6)), dtype=np.int16)
L, R = P @ V[:6] % 3, P @ V[6:] % 3
buckets = {}
for i, (n, v) in enumerate(zip(P.sum(1), R)):
    buckets.setdefault((int(n), *v), []).append(i)
profiles = np.array([np.r_[p, P[j]] for p, v in zip(P, L)
                     for j in buckets.get((18-int(p.sum()), *(-v % 3)), ())],
                    dtype=np.int16)

def rank3(A):
    A = A.copy() % 3
    r = 0
    for c in range(A.shape[1]):
        piv = next((i for i in range(r, len(A)) if A[i,c]), None)
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        A[r] = A[r] * int(A[r,c]) % 3
        for i in range(r+1, len(A)):
            A[i] = (A[i] - A[i,c]*A[r]) % 3
        r += 1
    return r

A = np.column_stack((np.ones(12, dtype=np.int16), V))
I = []
for i in range(12):
    if rank3(A[I+[i]]) > len(I):
        I.append(i)
J = [i for i in range(12) if i not in I]
assert len(I) == 5
hs = np.array(list(product(range(3), repeat=len(J))), dtype=np.int16)
hits = ((profiles[:, J] @ hs.T) % 3 == 0).sum(axis=0)
print("single-height: pivot cells (0-based), projected profiles, normalized labelings,"
      " tripling failures, min/max #tripling profiles:",
      I, len(profiles), len(hs), int((hits == 0).sum()), int(hits.min()), int(hits.max()))
i = int(hits.argmin())
h = np.zeros(12, dtype=np.int16)
h[J] = hs[i]
if hits[i]:
    x = 3*profiles[np.flatnonzero(profiles @ h % 3 == 0)[0]]
    print("minimum case: h, selection, ordinary sum:",
          h.tolist(), x.tolist(), (x @ np.column_stack((V,h))).tolist())
else:
    print("first height residue labeling failing tripling:", h.tolist())

# Projected interior witnesses for the split family, independent of all heights.
# Test the small bank of profiles in {3,6}^12 of total 54.
cube = np.array([bits(i,3) for i in range(8)], dtype=np.int16)
subs = list(combinations(range(8),6))
ys = []
for C in combinations(range(12),6):
    y = np.ones(12, dtype=np.int16)
    y[list(C)] += 1
    if y[6:].sum() % 3 == 0:
        ys.append(y)
Y = np.array(ys)
hist = Counter()
miss = []
for U in subs:
    for W in subs:
        valid = np.all(Y @ cube[list(U)+list(W)] % 3 == 0, axis=1)
        n = int(valid.sum())
        hist[n] += 1
        if not n:
            miss.append((U,W))
print("split geometry: number of {3,6} interior projected profiles -> support pairs:",
      sorted(hist.items()))
print("first missed geometries:", miss[:4])
```
