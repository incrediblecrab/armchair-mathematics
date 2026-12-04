```python
from itertools import product, permutations, combinations, islice
from collections import Counter
import numpy as np

# Mixed ternary group; put the four long coordinates first.
# A is the long-to-long block, b the short output row on long inputs.
# If Y at exponent 3 works using long basis terms alone, (q/3)*Y
# works at every q=3^a >= 9, for every lift of A and every short row.
V = np.array(list(product(range(3), repeat=4)), dtype=np.int16)
s = V.sum(1)
R = (-V @ V.T) % 3
powers = np.array([27, 9, 3, 1])
permtab = [(V[:, p] @ powers).astype(np.int16)
           for p in permutations(range(4)) if p != (0, 1, 2, 3)]
it = combinations(range(1, 81), 4)
hist = Counter()
reps = []
while batch := list(islice(it, 4096)):
    I = np.array(batch, dtype=np.int16)
    a, b, c, d = (R[I[:, j]] for j in range(4))
    valid = ~np.any((a[:, 1:] | b[:, 1:] | c[:, 1:] | d[:, 1:]) == 0, axis=1)
    nhit = np.count_nonzero(s + a + b + c + d == 12, axis=1)
    vals, nums = np.unique(nhit[valid], return_counts=True)
    hist.update({int(v): 24*int(n) for v, n in zip(vals, nums)})
    I = I[valid & (nhit == 0)]
    # Retain exactly one sorted-row representative per column-permutation orbit.
    radix = np.array([81**3, 81**2, 81, 1], dtype=np.int64)
    keys = I @ radix
    for tab in permtab:
        if not len(I):
            break
        keep = (np.sort(tab[I], axis=1) @ radix) >= keys
        I, keys = I[keep], keys[keep]
    reps.extend(I.tolist())
assert sum(hist.values()) == 80*78*72*54
print("GL4(F3)", sum(hist.values()), "ruled out at every q>=9",
      sum(hist.values())-hist[0], "remaining", hist[0],
      "remaining row/column orbits", len(reps), flush=True)

# For EVERY remaining orbit try the centered lift and one general lift
# at q=9. Cover all 81 short rows b simultaneously. Do not select any
# second-atom singleton or short basis term: this makes the certificate
# independent of the short-input column and its diagonal unit.
rng = np.random.default_rng(20261204)
Y = np.array(list(product(range(9), repeat=4)), dtype=np.int16)
rng.shuffle(Y)
sy = Y.sum(1)
pr = (Y % 3) @ powers
forms = (V @ V.T) % 3
mask = np.zeros((81, 4, 2), dtype=np.uint64)
for j in range(81):
    for r in range(3):
        value = sum(1 << int(i) for i in np.flatnonzero(forms[j] == r))
        mask[j, r] = (value & ((1 << 64)-1), value >> 64)

def cover(A):
    found = np.zeros(2, dtype=np.uint64)
    for start, end in [(0, 192), (192, len(Y))]:
        Z = Y[start:end]
        v = (Z @ A.T) % 9
        for alpha in (0, 1):
            X = (-alpha-v) % 9
            delta = 36 - (sy[start:end] + X.sum(1) + alpha)
            # The forced short count equals delta precisely when 0<=delta<3
            # and b*Y = -alpha-delta mod 3.
            r = np.where((delta >= 0) & (delta < 3), (-alpha-delta) % 3, 3)
            found |= np.bitwise_or.reduce(mask[pr[start:end], r], axis=0)
        if int(found[0]).bit_count()+int(found[1]).bit_count() == 81:
            break
    return int(found[0]) + (int(found[1]) << 64)

for mode in ("centered", "general"):
    failures = Counter()
    worst = None
    for indices in reps:
        base = V[indices]
        A = (np.where(base == 2, -1, base) if mode == "centered"
             else base + 3*rng.integers(0, 3, size=(4, 4), dtype=np.int16))
        covered = cover(A)
        missing = 81-covered.bit_count()
        failures[missing] += 1
        if missing and (worst is None or missing > worst[0]):
            i = next(i for i in range(81) if not ((covered >> i) & 1))
            worst = (missing, A.tolist(), V[i].tolist())
    good = sum((81-f)*v for f, v in failures.items())
    print(mode, "long blocks", len(reps), "(long block, short row) certified",
          good, "of", 81*len(reps), "short-column/diagonal completions per case",
          81*2, "missing-row histogram", sorted(failures.items()),
          "worst restricted failure (missing count, A, b)", worst, flush=True)
```
