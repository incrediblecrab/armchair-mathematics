```python
import hashlib
import tempfile
from functools import lru_cache
from math import comb
from pathlib import Path

import numpy as np

work = Path(tempfile.mkdtemp(prefix="kalai16-fan-", dir="."))
print("workspace", work, flush=True)
n = 16
chords = [(i, j) for i in range(n) for j in range(i + 2, n)
          if (i, j) != (0, n - 1)]
bit = {e: k for k, e in enumerate(chords)}
M = comb(26, 13) // 14
rng = np.random.Generator(np.random.PCG64(160001))

def mask(edges):
    x = np.zeros(2, dtype=np.uint64)
    for e in edges:
        k = bit[e]
        x[k // 64] |= np.uint64(1 << (k % 64))
    return x

@lru_cache(None)
def triang(i, j):
    if j - i <= 2:
        return np.zeros((1, 2), dtype=np.uint64)
    parts = []
    for k in range(i + 1, j):
        m = mask(e for e in [(i, k), (k, j)] if e in bit)
        a, b = triang(i, k), triang(k, j)
        parts.append(((a[:, None, :] | b[None, :, :]) | m).reshape(-1, 2))
    return np.concatenate(parts)

T = triang(0, 15)
triang.cache_clear()
assert len(T) == comb(28, 14) // 15
np.save(work / "triang.npy", T)
aid, bid = bit[0, 2], bit[0, 14]

def has(k):
    return ((T[:, k // 64] >> np.uint64(k % 64)) & np.uint64(1)).astype(bool)

def ids(x):
    return np.flatnonzero(x).astype(np.int32)

def keys(x):
    return np.ascontiguousarray(x).view("V16").ravel()

A, B = has(aid), has(bid)
fan = mask((0, j) for j in range(2, 15))
pool = ((T[:, 0] & fan[0]) | (T[:, 1] & fan[1])) != 0
assert np.array_equal(pool, ~has(bit[1, 15]))
C, L, R, D = map(ids, (A & B, A & ~B, B & ~A, pool & ~A & ~B))
print("pool, common, left, right, outside both:",
      int(pool.sum()), len(C), len(L), len(R), len(D), flush=True)

# Delete tip 1 on the left and tip 15 on the right. This cyclic
# isomorphism of the two 15-gons sends the excluded ear to the excluded ear.
f = {0: 2, **{j: j + 1 for j in range(2, 14)}, 14: 0, 15: 1}
left = T[L]
image = np.broadcast_to(mask([(0, 14)]), left.shape).copy()
for k, (i, j) in enumerate(chords):
    if 1 in (i, j) or (i, j) == (0, 2):
        continue
    e = tuple(sorted((f[i], f[j])))
    h = bit[e]
    image[:, h // 64] |= (
        ((left[:, k // 64] >> np.uint64(k % 64)) & np.uint64(1))
        << np.uint64(h % 64)
    )
rk = keys(T[R])
order = np.argsort(rk)
pos = np.searchsorted(rk[order], keys(image))
assert np.all(pos < len(R))
partners = R[order[pos]]
assert np.array_equal(T[partners], image)
assert len(np.unique(partners)) == len(R) == len(L)
assert not np.any(left & image)
print("exact perfect disjointness matching:", len(partners), flush=True)

owner = np.full(len(T), -1, np.int32)
owner[C] = np.arange(len(C), dtype=np.int32)
owner[L] = owner[partners] = np.arange(len(C), M, dtype=np.int32)
U = np.concatenate((T[C], left | image))
load = np.r_[np.ones(len(C), np.int8), np.full(len(L), 2, np.int8)]
extra = np.zeros(M, np.int8)
todo = D.copy()

for sweep, (width, single) in enumerate(
    [(24, True), (48, True), (96, True), (192, True),
     (96, False), (192, False), (384, False)], 1
):
    if not len(todo):
        break
    rng.shuffle(todo)
    avail = ids(extra == 0) if single else np.arange(M, dtype=np.int32)
    batch = max(128, 98304 // width)
    for start in range(0, len(todo), batch):
        rows = todo[start:start + batch]
        picks = avail[rng.integers(len(avail), size=(len(rows), width),
                                   dtype=np.int32)]
        ok = (((U[picks, 0] & T[rows, 0, None]) |
               (U[picks, 1] & T[rows, 1, None])) == 0)
        if single:
            ok &= (extra[picks] == 0)
        good = np.flatnonzero(ok.any(axis=1))
        if not len(good):
            continue
        chosen = picks[good, ok[good].argmax(axis=1)]
        bins, first = np.unique(chosen, return_index=True)
        members = rows[good[first]]
        owner[members] = bins
        U[bins] |= T[members]
        extra[bins] += 1
        load[bins] += 1
    todo = todo[owner[todo] < 0]
    print("extension sweep", sweep, "unplaced", len(todo), flush=True)

if 0 < len(todo) <= 2000:
    for t in todo:
        ok = ids(((U[:, 0] & T[t, 0]) | (U[:, 1] & T[t, 1])) == 0)
        if len(ok):
            b = ok[np.argmin(load[ok])]
            owner[t] = b
            U[b] |= T[t]
            load[b] += 1
    todo = todo[owner[todo] < 0]

np.save(work / "fan-owner.npy", owner)
covered = ids(owner >= 0)
s = covered[np.argsort(owner[covered], kind="stable")]
sizes = np.bincount(owner[s], minlength=M)
assert np.all(sizes > 0) and np.array_equal(sizes, load)
starts = np.cumsum(sizes) - sizes
checks = 0
for j in range(1, int(sizes.max())):
    offsets = starts[sizes > j]
    for i in range(j):
        assert not np.any(T[s[offsets + i]] & T[s[offsets + j]])
        checks += len(offsets)
assert np.all(pool[covered])
assert np.array_equal(np.sort(todo), ids(pool & (owner < 0)))
print("verified covered / pool:", len(s), "/", int(pool.sum()),
      "bins:", len(sizes), "disjoint pairs checked:", checks,
      "bin-size histogram:", dict(zip(*[x.tolist() for x in np.unique(sizes, return_counts=True)])),
      "unplaced:", len(todo), flush=True)
print("owner SHA256 (signed little-endian int32, -1 if unassigned):",
      hashlib.sha256(owner.astype("<i4", copy=False).tobytes()).hexdigest())
if not len(todo):
    assert np.array_equal(owner >= 0, pool)
    print("FAN ORBIT CERTIFIED")
else:
    print("first remaining chord masks (low, high):", T[todo[:8]].tolist())
```
