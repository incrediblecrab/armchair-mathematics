```python
import itertools, math, shutil, tempfile, time
from pathlib import Path
import numpy as np

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="egz9_"))
D = np.array(list(itertools.product(range(3), repeat=3)), dtype=np.int16)
pw = np.array([9, 3, 1], dtype=np.int16)
idx = np.indices((27, 27, 27)).reshape(3, -1).T
A = D[idx]
det = (A[:, 0] * np.cross(A[:, 1], A[:, 2])).sum(axis=1)
A = A[det % 3 != 0]
assert len(A) == 11232
act = (((D[None, :, :] @ A) % 3) @ pw).astype(np.uint8)

# Every spanning row multiset can be put in a basis containing 9,3,1.
# Sort its six extra rows; the sixth is forced by the zero row sum.
five = np.array(list(itertools.combinations_with_replacement(range(27), 5)), dtype=np.uint8)
last = ((-1 - D[five].sum(axis=1)) % 3) @ pw
ok = last >= five[:, -1]
six = np.column_stack((five[ok], last[ok])).astype(np.uint8)
rows = np.sort(np.column_stack((np.tile([9, 3, 1], (len(six), 1)), six)), axis=1).astype(np.uint8)
normalized = sorted(map(bytes, rows))
seen, reps, masses = set(), [], []
for key in normalized:
    if key in seen:
        continue
    r = np.frombuffer(key, dtype=np.uint8)
    images = np.sort(act[:, r], axis=1)
    has_basis = np.logical_and.reduce([(images == j).any(axis=1) for j in (9, 3, 1)])
    seen.update(map(bytes, images[has_basis]))
    stab = int((images == r).all(axis=1).sum())
    aut = stab * math.prod(math.factorial(int(n)) for n in np.bincount(r))
    assert math.factorial(9) % aut == 0
    reps.append(r)
    masses.append(math.factorial(9) // aut)
assert seen == set(normalized)
gaussian = math.prod(3**8 - 3**j for j in range(3)) // math.prod(27 - 3**j for j in range(3))
assert sum(masses) == gaussian
K = np.array(reps)
print("normalized multisets, kernel orbits, labeled subspaces:", len(normalized), len(K), gaussian)

# For z=3v, cap feasibility only depends on e_i=floor((8-c_i)/3).
# Each coarse pattern has [t^(deficit-3 sum e)](1+t+t^2)^9 refinements.
coarse = np.array(list(itertools.product(range(3), repeat=9)), dtype=np.int8)
poly = np.array([1], dtype=np.int64)
for _ in range(9):
    poly = np.convolve(poly, [1, 1, 1])
miss = []
for B, deficit in ((2, 5), (3, 14)):
    s = deficit - 3 * coarse.sum(axis=1)
    keep = (s >= 0) & (s <= 18)
    E = coarse[keep]
    weights = poly[s[keep]]
    limits = 2 - E
    raw_misses = labeled_misses = coarse_misses = 0
    affected = set()
    for i, r in enumerate(K):
        u = (D @ D[r].T) % 3
        lengths = 3 * u.sum(axis=1)
        u = u[(lengths >= 45 - 9*B) & (lengths <= 45)]
        bad = ~(u[None, :, :] <= limits[:, None, :]).all(axis=2).any(axis=1)
        nbad = int(weights[bad].sum())
        if nbad:
            affected.add(i)
            coarse_misses += int(bad.sum())
            raw_misses += nbad
            labeled_misses += masses[i] * nbad
            miss.extend((i, B, *map(int, e)) for e in E[bad])
    print("B", B, "exact deficits/kernel", int(weights.sum()),
          "orbit-rep x labeled-deficit cases", len(K)*int(weights.sum()),
          "3v misses", raw_misses, "affected kernel orbits", len(affected),
          "coarse misses", coarse_misses, "fully labeled misses", labeled_misses)

np.savez_compressed(work/"stage1.npz", K=K, masses=masses,
                    miss=np.array(miss, dtype=np.int16).reshape(-1, 11))
print("artifact", work/"stage1.npz", "compiler", shutil.which("g++"),
      "seconds", round(time.monotonic()-start, 2))
```
