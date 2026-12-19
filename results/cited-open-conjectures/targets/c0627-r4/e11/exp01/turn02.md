```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import json
import numpy as np

work = Path("egz13-z_46an05")
atlas = json.loads((work / "caps.json").read_text())
assert len(atlas[15]) == 1756

# Neither (2,2,2,2) nor (2,2,2,3) survived. Test whether the reserves
# themselves force three disjoint sixes before considering individual lifts.
digits = np.array([[x // 3**j % 3 for j in range(4)] for x in range(81)],
                  dtype=np.int16)
powers = np.array([1, 3, 9, 27])
third = ((-digits[:, None, :] - digits[None, :, :]) % 3) @ powers
thirdbit = [[1 << int(z) for z in row] for row in third]
extensions = Counter()
def extend(C, avail):
    extensions[len(C)] += 1
    while avail:
        bit = avail & -avail
        avail ^= bit
        x = bit.bit_length() - 1
        future = avail
        for y in C:
            future &= ~thirdbit[x][y]
        extend(C + (x,), future)

full = (1 << 81) - 1
for C in atlas[15]:
    blocked = sum(1 << x for x in C)
    for x, y in combinations(C, 2):
        blocked |= thirdbit[x][y]
    extend(tuple(C), full ^ blocked)
print("extensions by size, counted from each representative:", sorted(extensions.items()),
      flush=True)

six = np.array(list(combinations(range(15), 6)), dtype=np.int16)
sixmask = (1 << six.astype(np.int32)).sum(axis=1).astype(np.int32)
pop = np.array([m.bit_count() for m in range(1 << 15)], dtype=np.int8)
fails = np.zeros(16, dtype=np.int64)
first = {}
sixcounts = Counter()
for ci, C in enumerate(atlas[15]):
    valid = np.all(digits[C][six].sum(axis=1) % 3 == 0, axis=1)
    A = sixmask[valid]
    sixcounts[len(A)] += 1
    # Index i gets two reserve copies iff its bit is in D. Three six-sets
    # fit iff their common intersection is empty and every pair overlap is in D.
    feasible = np.zeros(1 << 15, dtype=np.bool_)
    j, k = np.triu_indices(len(A))
    overlap, union = A[j] & A[k], A[j] | A[k]
    for i, a in enumerate(A):
        off = j.searchsorted(i)
        b, c = overlap[off:], union[off:]
        ok = (a & b) == 0
        feasible[(b | (a & c))[ok]] = True
    for bit in range(15):
        halves = feasible.reshape(-1, 2, 1 << bit)
        halves[:, 1, :] |= halves[:, 0, :]
    missing = np.flatnonzero(~feasible)
    fails += np.bincount(pop[missing], minlength=16)
    for d in range(9, 15):
        if d not in first:
            bad = missing[pop[missing] == d]
            if len(bad):
                first[d] = (ci, C, [C[i] for i in range(15) if int(bad[0]) >> i & 1])

from math import comb
print("distinct six-set counts per cap, min/max:", min(sixcounts), max(sixcounts))
print("doubled / tested / failed (three disjoint sixes, each on distinct carriers):")
for d in range(16):
    print(d, len(atlas[15]) * comb(15, d), int(fails[d]))
print("first failures for d=9..14 (cap index, cap, doubled):", first)
maxcap = max(extensions)
mind = 29 - maxcap
print("max cap size:", maxcap, "minimum doubles in 29 triple-free reserves:", mind)
if 0 <= mind <= 15 and fails[mind] == 0:
    print("ALL triple-free 29-reserves force three disjoint residue-zero sixes:",
          "choose 15 support points including", mind, "doubled points.")
```
