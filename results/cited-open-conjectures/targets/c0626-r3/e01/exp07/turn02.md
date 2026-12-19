```python
from itertools import product, permutations, combinations
from collections import Counter
from math import comb, factorial
import numpy as np

def det(M):
    if len(M) == 1:
        return M[0][0]
    return sum((-1)**j * a * det(tuple(r[:j] + r[j+1:] for r in M[1:]))
               for j, a in enumerate(M[0]))

def orbits(rows, d, p):
    perms = list(permutations(range(d)))
    out = Counter()
    for M in combinations(rows, d):
        if det(M) % p:
            rep = min(tuple(sorted(tuple(r[j] for j in perm) for r in M))
                      for perm in perms)
            out[rep] += factorial(d)
    return out

def vectors(q, d):
    return np.array(list(product(range(q), repeat=d)), dtype=np.int16)

# A basis-only witness at exponent b scales to every q divisible by b:
# multiply x,y by q/b; the bounds become (b-1)q/b <= q-1.
# For the mixed binary group this also kills the short output coordinate
# whenever q/b is even. No singleton or extra pair needs to be scaled.
signs = orbits(list(product((-1, 1), repeat=4)), 4, 3)
Y = vectors(9, 4)
ys = Y.sum(1)
B = np.array([comb(8, i) for i in range(9)], dtype=np.int64)
wy = B[Y].prod(1)
# Per-matrix sum is bounded by 2**32 * 70**4 < 2**63.
sign_lo, sign_hi, sign_bad = None, 0, []
for M, mult in signs.items():
    X = (-Y @ np.array(M).T) % 9
    hit = (ys + X.sum(1) == 36)
    N = int(np.sum(wy[hit] * B[X[hit]].prod(1)))
    if sign_lo is None or N < sign_lo[0]:
        sign_lo = (N, M, int(hit.sum()))
    sign_hi = max(sign_hi, N)
    if not N:
        sign_bad.append((M, mult))
print("pure ternary sign matrices", sum(signs.values()), "orbits", len(signs),
      "basis-only N36 min (value, matrix, count-vectors)", sign_lo,
      "max", sign_hi, "zero matrices", sum(m for _, m in sign_bad), flush=True)

A4 = orbits(list(product(range(4), repeat=3)), 3, 2)
assert sum(A4.values()) == 168 * 2**9
Y4 = vectors(4, 3)
s4 = Y4.sum(1)
fail4 = {}
hist4 = Counter()
for M, mult in A4.items():
    X = (-Y4 @ np.array(M).T) % 4
    hits = int(np.count_nonzero(s4 + X.sum(1) == 12))
    hist4[hits] += mult
    if not hits:
        fail4[M] = mult
print("binary long blocks mod 4", sum(A4.values()), "orbits", len(A4),
      "basis-only failing blocks", hist4[0], "failing orbits", len(fail4),
      "count-vector histogram", sorted(hist4.items()), flush=True)

# Only failing mod-4 blocks need their mod-8 lifts checked.
Y8 = vectors(8, 3)
s8 = Y8.sum(1, dtype=np.int16)
lift = 4 * vectors(2, 3)
fail8 = 0
example8 = None
for M, mult in fail4.items():
    R = [(np.array(r, dtype=np.int16) + lift) for r in M]
    a, b, c = [(-r @ Y8.T) % 8 for r in R]
    length = s8 + a[:, None, None, :] + b[None, :, None, :] + c[None, None, :, :]
    misses = ~np.any(length == 24, axis=-1)
    fail8 += mult * int(misses.sum())
    if example8 is None and np.any(misses):
        i, j, k = np.argwhere(misses)[0]
        example8 = [R[0][i].tolist(), R[1][j].tolist(), R[2][k].tolist()]
print("binary long blocks mod 8", sum(A4.values()) * 512,
      "basis-only failing blocks", fail8, "first failure", example8)
```
