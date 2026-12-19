```python
import itertools, math, time
from collections import Counter
from pathlib import Path
import numpy as np

start = time.monotonic()
work = Path("/tmp/egz9_ux3bm058")
with np.load(work / "stage1.npz") as f:
    K, miss = f["K"], f["miss"]
D = np.array(list(itertools.product(range(3), repeat=3)), dtype=np.int16)
pw = np.array([9, 3, 1], dtype=np.int16)
A = D[np.indices((27, 27, 27)).reshape(3, -1).T]
A = A[(A[:, 0] * np.cross(A[:, 1], A[:, 2])).sum(axis=1) % 3 != 0]
act = (((D[None, :, :] @ A) % 3) @ pw).astype(np.uint8)
tails = np.array(list(itertools.product(range(3), repeat=9)), dtype=np.uint8)
tails = [tails[tails.sum(axis=1) == s] for s in range(19)]
p9 = 9 ** np.arange(8, -1, -1, dtype=np.int64)
cases, orbit_sizes = [], []
for B, deficit, expected in ((2, 5, 1782), (3, 14, 634635)):
    sub = miss[miss[:, 1] == B]
    raw_total = class_total = 0
    by_kernel = Counter()
    for i in np.unique(sub[:, 0]):
        r = K[i]
        images = act[:, r]
        valid = (np.sort(images, axis=1) == r).all(axis=1)
        perms = np.unique(np.argsort(images[valid], axis=1, kind="stable"), axis=0)
        E = sub[sub[:, 0] == i, 2:].astype(np.uint8)
        d = np.concatenate([3*e + tails[deficit - 3*int(e.sum())] for e in E])
        assert (d.sum(axis=1) == deficit).all() and (d <= 8).all()
        raw_total += len(d)

        # First quotient by permutations of equal rows. Stable sorting above
        # then carries each internally sorted block intact to its destination.
        cuts = np.r_[0, np.flatnonzero(r[:-1] != r[1:]) + 1, 9]
        for lo, hi in zip(cuts[:-1], cuts[1:]):
            if hi-lo > 1:
                d[:, lo:hi].sort(axis=1)
        keys, counts = np.unique(d @ p9, return_counts=True)
        d = ((keys[:, None] // p9) % 9).astype(np.int64)
        canon = keys.copy()
        for p in perms:
            np.minimum(canon, d @ p9[np.argsort(p)], out=canon)
        reps, inv = np.unique(canon, return_inverse=True)
        sizes = np.zeros(len(reps), dtype=np.int64)
        np.add.at(sizes, inv, counts)
        assert np.isin(reps, keys).all() and sizes.sum() == counts.sum()
        dec = (reps[:, None] // p9) % 9
        cases.append(np.column_stack((np.full(len(dec), i), np.full(len(dec), B), dec)))
        orbit_sizes.append(sizes)
        class_total += len(dec)
        by_kernel[int(i)] = len(dec)
    assert raw_total == expected
    print("B", B, "exact 3v misses before/after symmetry:", raw_total, class_total,
          "largest kernel batches:", by_kernel.most_common(5))

cases = np.concatenate(cases).astype(np.int16)
orbit_sizes = np.concatenate(orbit_sizes)
assert len(cases) == len(orbit_sizes) and orbit_sizes.sum() == 636417
np.savez_compressed(work / "stage2.npz", K=K, cases=cases, sizes=orbit_sizes)
print("artifact", work / "stage2.npz", "seconds", round(time.monotonic()-start, 2))
```
