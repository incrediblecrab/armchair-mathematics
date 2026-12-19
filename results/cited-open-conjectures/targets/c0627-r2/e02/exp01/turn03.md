```python
from itertools import permutations
from math import comb
import numpy as np

reps = [
    (1,3,9,27,121), (1,3,9,27,161), (1,3,9,27,175),
    (1,3,9,56,201), (1,3,9,56,230), (1,3,44,98,216),
    (1,3,44,103,233), (1,3,44,180,215), (1,3,49,126,180),
    (1,3,49,144,198), (1,3,49,233,238), (1,3,72,121,126),
    (1,3,126,144,238),
]
pw = 3**np.arange(5, dtype=np.int64)
V = np.arange(243)[:, None] // pw % 3
choose = np.array([comb(8,i) for i in range(9)], dtype=np.int64)

# Restrict second-frame counts to t = 3v + delta*e1, delta = 1 or 2.
# Only the first lifted column can affect F*t modulo 9. The first-frame
# counts are then uniquely forced in [0,8]^5. No carry tables are used.
T = np.tile(3*V, (2,1))
T[:,0] += np.repeat([1,2], len(V))
ways_t = choose[T].prod(axis=1)
assert len({tuple(t) for t in T.tolist()}) == 486
seen = set()
best_count = None
best_indexed = None
total_ordered = 0

for cols in reps:
    F0 = V[list(cols)].T
    orbit = {tuple(sorted((pw @ F0[list(p),:]).tolist()))
             for p in permutations(range(5))}
    assert seen.isdisjoint(orbit)
    seen.update(orbit)
    mass = 120*len(orbit)
    total_ordered += mass
    fb = V @ F0.T
    assert np.unique(fb % 3, axis=0).shape[0] == 243
    assert not np.isin(((-fb) % 3).sum(1)+V.sum(1), [14,15]).any()

    lo_count, lo_index = 487, None
    neither, only42, only45, both = 0, 0, 0, 0
    for z, height in enumerate(V):
        F = F0.copy()
        F[:,0] += 3*height
        a = (-T @ F.T) % 9
        length = a.sum(1) + T.sum(1)
        m42, m45 = length == 42, length == 45
        n42, n45 = int(m42.sum()), int(m45.sum())
        if n42 and n45: both += 1
        elif n42: only42 += 1
        elif n45: only45 += 1
        else: neither += 1

        # A length-42 choice uses all three triple indices to reach 45;
        # a length-45 choice uses none. The indexed contributions are disjoint.
        ok = m42 | m45
        weights = choose[a[ok]].prod(axis=1) * ways_t[ok]
        assert 70**10 <= np.iinfo(np.int64).max
        indexed = sum(map(int, weights))
        count = n42+n45
        lo_count = min(lo_count, count)
        lo_index = indexed if lo_index is None else min(lo_index, indexed)
        rec = (count, cols, z, n42, n45)
        best_count = rec if best_count is None else min(best_count, rec)
        rec = (indexed, cols, z, n42, n45)
        best_indexed = rec if best_indexed is None else min(best_indexed, rec)

    print(cols, "ordered", mass, "(neither,only42,only45,both)",
          (neither,only42,only45,both), "min patterns", lo_count,
          "min indexed contribution", lo_index)

assert total_ordered == 68400
print("minimum pattern count:", best_count)
print("minimum indexed contribution:", best_indexed)
print("number of exceptional ordered lifts covered:", total_ordered*3**25)
```
