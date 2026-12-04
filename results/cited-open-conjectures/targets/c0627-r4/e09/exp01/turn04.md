```python
# Close the W=15 full-Sigma_10 filter with the opposite-pair test itself.
# A six-reserve relation has j=2, so F(j) is already the whole space.
from collections import Counter
from itertools import combinations
import numpy as np

P = np.array([1, 3, 9, 27])
X = np.arange(81)[:, None] // P % 3
A = ((X[:, None] + X) % 3) @ P
N = (-X % 3) @ P
diff = A[:, N]
dirs = np.minimum(diff, N[diff]).tolist()
frame = (0, 1, 3, 9, 27)

# Choose any ten fully reserved carriers. Three distinct carrier indices
# of residue sum zero give coefficients (2,2,2); disjoint equal-sum
# pairs give (1,1,2,2). Both have length six. Absent either, no residue
# occurs three times and at most one occurs twice. On distinct residues
# all unoriented pair directions must differ: shared endpoints give a
# zero triple, disjoint endpoints rearrange to an equal-sum pair.
# Ten distinct residues are impossible (45 > 40 directions). Thus only
# nine distinct residues with one repeated need computation. They span
# dimension four (36 > 13 directions), so we can fix the standard frame.
used0 = sum(1 << dirs[a][b] for a, b in combinations(frame, 2))
assert used0.bit_count() == 10

def supports(C, lo, used):
    if len(C) == 9:
        yield C
        return
    for a in range(lo, 81):
        if a in frame:
            continue
        new = 0
        for b in C:
            bit = 1 << dirs[a][b]
            if (used | new) & bit:
                break
            new |= bit
        else:
            yield from supports(C + (a,), a + 1, used | new)

def indexed_six(C):
    d = np.zeros((7, 81), dtype=np.int64)
    d[0, 0] = 1
    for a in C:
        for _ in range(2):
            d[1:] = d[1:] + d[:-1][:, A[N[a]]]
    return int(d[6, 0])

hist = Counter()
duplicate_hist = Counter()
first = None
for C in supports(frame, 0, used0):
    n = indexed_six(C)
    hist[n] += 1
    if n == 0:
        for a in C:
            duplicate_hist[indexed_six(C + (a,))] += 1
    elif first is None:
        for I in combinations(range(18), 6):
            b = tuple(I.count(2*i) + I.count(2*i+1) for i in range(9))
            if not np.any((np.array(b) @ X[list(C)]) % 3):
                first = (C, b, tuple((-z) % 3 for z in b), n)
                break

print("Frame-containing nine-residue supports:", sum(hist.values()))
print("Indexed six-zero count on nine doubled representatives -> supports:",
      sorted(hist.items()))
print("If nine representatives missed, counts after adding the repeated carrier:",
      sorted(duplicate_hist.items()))
print("Full-Sigma_10 placements not certified by this reduction:",
      duplicate_hist[0])
print("Example (residues, b, opposite c, indexed six-zero count):", first)
```
