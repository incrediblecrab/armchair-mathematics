```python
import itertools
import math
import shutil
import tempfile
from pathlib import Path

import numpy as np

work = Path(tempfile.mkdtemp(prefix="translate33-", dir="."))
m = np.arange(2048, dtype=np.uint16)
pc = np.array([i.bit_count() for i in range(2048)], dtype=np.uint8)

# CRT rows: row j contains the x-coordinates (mod 11) at height j (mod 3).
# The full affine group acts as AGL(1,11) on columns and S3 on rows.
actions = []
for u in range(1, 11):
    for v in range(11):
        g = np.zeros(2048, dtype=np.uint16)
        for x in range(11):
            g |= ((m >> x) & 1) << ((u*x + v) % 11)
        actions.append(g)
actions = np.stack(actions)

unseen = set(range(2048))
orbits = []
while unseen:
    orb = np.unique(actions[:, min(unseen)])
    unseen.difference_update(map(int, orb))
    orbits.append(orb)
orbits.sort(key=lambda o: (-len(o), int(o[0])))

perms = []
normalizers = []
weights = []
for orb in orbits:
    p = np.searchsorted(orb, actions[:, orb]).astype(np.int16)
    perms.append(p)
    # normalizers[i] lists every g sending local mask i to local mask 0.
    normalizers.append(np.nonzero(p.T == 0)[1].reshape(len(orb), -1))
    weights.append(int(pc[orb[0]]))
assert sum(map(len, orbits)) == 2048

corr = np.empty((11, 2048, 2048), dtype=np.uint8)
for h in range(11):
    rotated = ((m << h) | (m >> (11-h))) & 2047
    corr[h] = pc[m[:, None] & rotated[None, :]]
powers = np.array([1 << i for i in range(17)], dtype=np.int32)

natural = np.zeros((3, 2048), dtype=np.uint64)
for t in range(33):
    natural[t % 3] |= ((m >> (t % 11)) & 1).astype(np.uint64) << t

totals = [0]*17
classes = [0]*17
hard = [0]*17
saved = []
row_perms = list(itertools.permutations(range(3)))
for types in itertools.combinations_with_replacement(range(len(orbits)), 3):
    i, j, l = types
    k = sum(weights[z] for z in types)
    if k > 16:
        continue
    a, bs, cs = (orbits[z] for z in types)
    nb, nc = len(bs), len(cs)
    ix = (0, np.arange(nb)[:, None], np.arange(nc)[None, :])
    original = ix[1]*nc + ix[2]
    minimal = np.ones((nb, nc), dtype=bool)
    stab = np.zeros((nb, nc), dtype=np.int16)

    # A lexicographic minimum has first mask a[0]. Compare to every
    # type-preserving affine image whose first mask is also a[0].
    for x, y, z in row_perms:
        if (types[x], types[y], types[z]) != types:
            continue
        ns = normalizers[i]
        for q in range(ns.shape[1]):
            g = ns[ix[x], q]
            image = perms[j][g, ix[y]]*nc + perms[l][g, ix[z]]
            minimal &= image >= original
            stab += image == original
    ib, ic = np.nonzero(minimal)
    s = stab[ib, ic].astype(np.int64)
    assert np.all(s > 0) and np.all(660 % s == 0)
    sizes = 660 // s
    totals[k] += int(sizes.sum())
    classes[k] += len(s)
    A, B, C = int(a[0]), bs[ib], cs[ic]

    # Sum 2^|B intersect (B+t)| over all shifts. Nonidentity shifts
    # occur in opposite pairs; count exact translational stabilizers too.
    scale = 1 << k
    acc = np.full(len(s), scale, dtype=np.int32)
    period = np.ones(len(s), dtype=np.int32)
    for h in range(1, 6):
        w = corr[h, A, A] + corr[h, B, B] + corr[h, C, C]
        acc += 2*powers[w]
        period += 2*(w == k)
    for h in range(11):
        w = corr[h, A, C] + corr[h, B, A] + corr[h, C, B]
        acc += 2*powers[w]
        period += 2*(w == k)
    assert np.all(acc % period == 0)
    Hscaled = acc // period - scale
    keep = 3*Hscaled > 2*scale
    hard[k] += int(keep.sum())
    masks = natural[0, A] | natural[1, B[keep]] | natural[2, C[keep]]
    saved.extend(zip(map(int, masks), map(int, Hscaled[keep]), map(int, sizes[keep])))

assert totals == [math.comb(33, k) for k in range(17)]
assert len({b for b, _, _ in saved}) == len(saved)
full = (1 << 33) - 1
for b, hs, _ in saved:
    k = b.bit_count()
    translates = {((b << t) | (b >> (33-t))) & full for t in range(33)}
    direct = sum(1 << (b & c).bit_count() for c in translates if c != b)
    assert direct == hs and 3*direct > 2*(1 << k)

np.save(work / "survivors.npy", np.array(sorted(saved), dtype=np.uint64).reshape(-1, 3))
print("k   affine_classes   orbit_size_sum   3H>2_classes")
for k in range(17):
    print(k, classes[k], totals[k], hard[k])
print("TOTAL classes:", sum(classes), "surviving classes:", len(saved))
print("Saved columns: natural Z/33 mask, 2^k H, affine orbit size.")
print("Survivor file:", work / "survivors.npy", "C++ compiler:", shutil.which("c++"))
```
