```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
import numpy as np

P = np.array([[(v >> i) & 1 for i in range(4)] for v in range(16)], dtype=np.int16)
cube = set(product(range(3), repeat=4))
for n in (8, 7):
    holes = sorted(cube - {t for t in cube if 0 <= n - sum(t) <= 7})
    print("fixed triples:", n, "missing divided sums:", holes)
    assert holes == [((0,)*4 if n == 8 else (2,)*4)]

def echelon(A):
    A = A.copy() % 3
    r, piv = 0, []
    for c in range(A.shape[1]):
        hits = np.flatnonzero(A[r:, c])
        if not len(hits):
            continue
        j = r + hits[0]
        A[[r, j]] = A[[j, r]]
        A[r] = A[r] * A[r, c] % 3
        f = A[:, c].copy()
        f[r] = 0
        A = (A - f[:, None] * A[r]) % 3
        piv.append(c)
        r += 1
        if r == len(A):
            break
    return A[:r], piv

@lru_cache(None)
def digits(d):
    return np.array(list(product(range(3), repeat=d)), dtype=np.int16)

def count_patterns(points):
    # All multiplicity vectors modulo 3 with marked length and sum both zero.
    n = len(points)
    H = np.column_stack((np.ones(n, dtype=np.int16), points)).T
    E, piv = echelon(H)
    free = sorted(set(range(n)) - set(piv))
    F = digits(len(free))
    X = np.empty((len(F), n), dtype=np.int16)
    X[:, free] = F
    X[:, piv] = (-F @ E[:, free].T) % 3
    return X

def ranks(X, B):
    _, piv = echelon(np.column_stack((X, B)))
    return (sum(c < X.shape[1] for c in piv), len(piv))

# For consistency we may average the equations over swaps of the two
# indices at each doubled site: every orbit size is invertible mod 3.
# Conversely, a solution in site variables gives a solution at all indices
# by taking both high parts equal. Unequal lifts are therefore not excluded
# by assumption.
maps = [tuple(sum(int(P[v, j]) << i for i, j in enumerate(perm))
              for v in range(16)) for perm in permutations(range(4))]
seen = set()
full, core12, full12, survivors = Counter(), Counter(), Counter(), []
layer_ranges = {12: [], 15: []}
reps = 0
for D in combinations(range(16), 11):
    if D in seen:
        continue
    orbit = {tuple(sorted(m[v] for v in D)) for m in maps}
    seen.update(orbit)
    mult = len(orbit)
    reps += 1
    for s in sorted(set(range(16)) - set(D)):
        pts = P[list(D) + [s]]
        X = count_patterns(pts)
        size = X.sum(axis=1)
        keep = (X[:, -1] <= 1) & ((size == 12) | (size == 15))
        X, size = X[keep], size[keep]
        raw = X @ pts
        assert np.all(raw % 3 == 0)
        B = ((size == 15).astype(np.int16)[:, None] - raw // 3) % 3
        is12 = size == 12
        in_core = is12 & (X[:, -1] == 0)
        rc = ranks(X[in_core, :-1], B[in_core])
        r12 = ranks(X[is12], B[is12])
        r = ranks(X, B)
        core12[rc] += mult
        full12[r12] += mult
        full[r] += mult
        if r[0] == r[1]:
            survivors.append((D, s, mult, r))
        weights = 1 << (X[:, :-1] == 1).sum(axis=1)
        for t in (12, 15):
            layer_ranges[t].append(int(weights[size == t].sum()))

assert len(seen) == 4368 and sum(full.values()) == 21840
print("doubled-support representatives:", reps, "labelled marked supports:", sum(full.values()))
print("rank(A), rank([A|four RHS]); frequencies over labelled marked supports")
print("12 only, omitting singleton:", sorted(core12.items()))
print("12 only, including singleton:", sorted(full12.items()))
print("12 and 15, including singleton:", sorted(full.items()))
print("indexed projected-zero subset counts, min/max:",
      {t: (min(a), max(a)) for t, a in layer_ranges.items()})
print("consistent marked supports:", sum(z[2] for z in survivors), "first five:", survivors[:5])
```
