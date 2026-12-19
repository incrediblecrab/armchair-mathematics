```python
import itertools
import random
from collections import Counter
from functools import lru_cache
import numpy as np

rng = random.Random(261123782)
sign = tuple(-1 if c == "-" else 1 for c in "--++-++-+-")
m, n, full = 10, 4, 1023
own = (np.arange(1024)[:, None] >> np.arange(m)) & 1

@lru_cache(None)
def fair(row):
    v = np.array(row, dtype=np.int16)
    held = (own * v).cumsum(axis=1)
    repair = np.maximum.accumulate(np.maximum(0, np.where(own, -v, v)), axis=1)
    return (4 * (held + repair) >= v.cumsum()).all(axis=1)

left, right, start = [], [], []
for s in range(1024):
    start.append(len(left))
    x = s
    while True:
        left.append(x)
        right.append(s ^ x)
        if x == 0:
            break
        x = (x - 1) & s
left, right, start = (np.asarray(z, dtype=np.intp) for z in (left, right, start))
assert len(left) == 3**10

def pack(b):
    return int.from_bytes(np.packbits(b, bitorder="little").tobytes(), "little")

@lru_cache(None)
def pair(a, b):
    ok = fair(a)[left] & fair(b)[right]
    u = np.logical_or.reduceat(ok, start)
    return pack(u), pack(u[::-1])

def signed(mag):
    return tuple(s * k for s, k in zip(sign, mag))

protos = dict.fromkeys(signed([k] * m) for k in (1, 2, 3))
for a, b in itertools.product((1, 2, 3), repeat=2):
    protos[signed([a if s < 0 else b for s in sign])] = None
while len(protos) < 64:
    protos[signed([rng.randint(1, 3) for _ in sign])] = None

def variants(p):
    rows = {p}
    flipped = list(p)
    flipped[5] *= -1
    rows.add(tuple(flipped))
    while len(rows) < 12:
        v = list(p)
        for j in rng.sample(range(m), rng.choice((1, 2, 2))):
            vals = (sign[j] * k for k in (1, 2, 3))
            if j == 5:
                vals = (-3, -2, -1, 1, 2, 3)
            v[j] = rng.choice([k for k in vals if k != p[j]])
        rows.add(tuple(v))
    return sorted(rows)

groups = []
for p in protos:
    group = []
    for a, b in itertools.combinations_with_replacement(variants(p), 2):
        u, rev = pair(a, b)
        flags = (1 if a[5] > 0 else 2) | (1 if b[5] > 0 else 2)
        group.append((u, rev, flags, a, b))
    groups.append(group)

hist = [Counter(), Counter()]
best = [(1025, None), (1025, None)]
prior = []
for group in groups:
    for u, _, flags, a, b in group:
        for _, rev, otherflags, c, d in prior:
            mixed = int((flags | otherflags) == 3)
            score = (u & rev).bit_count()
            hist[mixed][score] += 1
            if score < best[mixed][0]:
                best[mixed] = (score, (a, b, c, d))
    prior.extend(group)

print("prototypes", len(groups), "distinct rows", fair.cache_info().currsize,
      "cached row pairs", pair.cache_info().currsize)
for label, h, (score, rows) in zip(("unanimous signs", "mixed column 6"), hist, best):
    counts = sorted(h.items())
    target = (sum(h.values()) + 1) // 2
    acc = 0
    for median, freq in counts:
        acc += freq
        if acc >= target:
            break
    print(label, "quartet tests", sum(h.values()), "min/median/max",
          (score, median, counts[-1][0]), "five lowest (score,frequency)", counts[:5])
    print("extremal rows", rows)
    a, b, c, d = rows
    def multiplicities(x, y):
        return np.add.reduceat((fair(x)[left] & fair(y)[right]).astype(np.int64), start)
    ab, cd = multiplicities(a, b), multiplicities(c, d)
    compatible = (ab > 0) & (cd[::-1] > 0)
    assert np.count_nonzero(compatible) == score
    print("pair support sizes", (np.count_nonzero(ab), np.count_nonzero(cd)),
          "fair recipient maps", int(ab @ cd[::-1]))
    if score <= 1:
        print("U12", hex(pack(ab > 0)), "U34", hex(pack(cd > 0)),
              "compatible masks", np.flatnonzero(compatible).tolist())
```
