```python
import hashlib
from math import comb
import numpy as np

n = 53
mask = (1 << n) - 1
batch = 32768

def compositions(total, k):
    if k == 1:
        yield (total,)
    else:
        for i in range(total + 1):
            for rest in compositions(total - i, k - 1):
                yield (i,) + rest

def rank(x):
    r = x.copy()
    for s in (1, 2, 4, 8, 16, 32):
        r ^= r >> s
    return r

def rotate(x):
    return ((x << 1) & mask) | (x >> 52)

def gray(r):
    return r ^ (r >> 1)

groups = {}
for h in (1, 3, 5):
    m = (n - 9*h) // 2
    choices = 1 << m
    raw = np.empty(comb(m+h-1, h-1) * choices, dtype=np.uint64)
    pos = 0

    # Start at a marked even gap. Each block is 01^8 followed by
    # arbitrary pairs 11 (extend the run) or 01 (start an odd run).
    for lengths in compositions(m, h):
        for lo in range(0, choices, batch):
            u = np.arange(lo, min(lo+batch, choices), dtype=np.uint64)
            x = np.zeros_like(u)
            k = 0
            for length in lengths:
                x = (x << 9) | 255
                for _ in range(length):
                    x = (x << 2) | 1 | (((u >> k) & 1) << 1)
                    k += 1
            assert k == m
            best = rank(x)
            for _ in range(1, n):
                x = rotate(x)
                np.minimum(best, rank(x), out=best)
            raw[pos:pos+len(u)] = best
            pos += len(u)

    assert pos == len(raw)
    raw.sort()
    rows = raw.reshape(-1, h)
    assert np.all(rows == rows[:, :1])  # exactly h choices of marked gap
    unique = rows[:, 0].copy()
    assert np.all(unique[1:] > unique[:-1])
    groups[h] = unique
    print("even gaps, marked words, necklaces:", h, pos, len(unique), flush=True)
    del raw, rows

ranks = np.concatenate(tuple(groups.values()))
five = groups[5]
del groups
ranks.sort()
gaps = np.diff(ranks)
assert np.all(gaps > 0)
cutoff = int("010101010", 2) << 44
assert int(ranks[0]) >= cutoff and int(ranks[-1]) == ((1 << 53)-2)//3
i = int(gaps.argmax())
print("cutoff, first rank, last rank:", cutoff, int(ranks[0]), int(ranks[-1]))
print("largest rank difference and its endpoints:",
      int(gaps[i]), int(ranks[i]), int(ranks[i+1]))
print("SHA256 of sorted ranks as little-endian uint64:",
      hashlib.sha256(ranks.astype("<u8", copy=False)).hexdigest())
del gaps
p = np.searchsorted(ranks, five)
touch = np.unique(np.concatenate((p-1, p)))
touch = touch[(touch >= 0) & (touch < len(ranks)-1)]
print("distinct internal tail pairs incident to five-gap necklaces:", len(touch))

lut = np.array([i.bit_count() for i in range(256)], dtype=np.uint8)
def weight(x):
    return lut[x.view(np.uint8).reshape(-1, 8)].sum(axis=1, dtype=np.uint8)

display_hist = np.zeros(54, dtype=np.int64)
rotation_hist = np.zeros_like(display_hist)
witnesses = {}
for lo in range(0, len(ranks)-1, batch):
    hi = min(lo+batch, len(ranks)-1)
    a, b = gray(ranks[lo:hi]), gray(ranks[lo+1:hi+1])
    d = weight(a ^ b)
    display_hist += np.bincount(d, minlength=54)
    bad = np.flatnonzero(d != 1)
    rotation_hist[1] += len(d) - len(bad)
    if len(bad):
        x, y = a[bad], b[bad]
        minimum = d[bad].copy()
        for _ in range(1, n):
            y = rotate(y)
            np.minimum(minimum, weight(x ^ y), out=minimum)
        rotation_hist += np.bincount(minimum, minlength=54)
        for label, js in (("displayed", np.arange(len(bad))),
                          ("necklace", np.flatnonzero(minimum != 1))):
            if len(js) and label not in witnesses:
                j = int(js[0])
                t = lo + int(bad[j])
                u, v = map(int, ranks[t:t+2])
                witnesses[label] = (u, v, f"{gray(u):053b}", f"{gray(v):053b}",
                                    int(d[bad[j]]), int(minimum[j]))

assert sum(display_hist) == sum(rotation_hist) == len(ranks)-1
for label, hist in (("displayed Hamming distance", display_hist),
                    ("minimum rotational distance", rotation_hist)):
    print(label, {i: int(c) for i, c in enumerate(hist) if c})
print("first witnesses (ranks, words, displayed and rotational distances):", witnesses)
```
