```python
from itertools import groupby
from math import comb, isqrt
from collections import Counter
import numpy as np

n, q, mid = 8278, 2069, 4139
fixed = {i*q+u for i in range(5) for u in range(3)} | {mid}
for ell in (8273, 8269, 4133, 4129):
    a, r = divmod(n-3, ell)
    fixed.update(b*ell+u for b in range(a+1) for u in range(r+4))
assert len(fixed) == 69 and fixed == {n-k for k in fixed}
free = sum(1 << k for k in range(mid) if k not in fixed)

def interval(lo, hi):
    return ((1 << (hi-lo+1))-1) << lo if lo <= hi else 0

def positions(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def runs(mask):
    return [(g[0], g[-1]) for _, it in groupby(enumerate(positions(mask)),
                                                lambda item: item[1]-item[0])
            for g in [[v for _, v in it]]]

# Propagate the joined zeros with necessary projections of the same four
# difference rows. For n mod ell >= 3 these are equivalent modulo ell
# to the four centered moments, by the falling-factorial basis change.
bands = {}
for ell in range(n//3+1, n+1):
    if any(ell % d == 0 for d in range(2, isqrt(ell)+1)):
        continue
    a, h = divmod(n, ell)
    if h < 3:
        continue
    bands[ell] = 0
    for b in range(a+1):
        bands[ell] |= interval(b*ell, min(mid-1, b*ell+h))

def allowed_layers(ell, active):
    ks = list(positions(active))
    a, h = divmod(n, ell)
    rows = np.zeros((1 << len(ks), 4), dtype=np.int32)
    for i, k in enumerate(ks):
        b, u = divmod(k, ell)
        w = (-1)**k * comb(a, b) * comb(h, u) % ell
        x = (n-2*k) % ell
        col = np.array([w*pow(x, j, ell) % ell for j in range(4)], dtype=np.int32)
        s = 1 << i
        chunk = rows[:s] + col
        rows[s:2*s] = np.where(chunk >= ell, chunk-ell, chunk)
    def pack(row):
        return ((row[:, 0].astype(np.int64)*ell + row[:, 1])*ell + row[:, 2])*ell + row[:, 3]
    keys = pack(rows)
    # A left subset needs a right subset with the even residues negated
    # and the odd residues unchanged. Reflection makes both projections equal.
    for j in (0, 2):
        rows[:, j] = np.where(rows[:, j], ell-rows[:, j], 0)
    ok = np.flatnonzero(np.isin(pack(rows), keys, kind="sort"))
    assert ok.size and ok[0] == 0
    mask = int(np.bitwise_or.reduce(ok))
    return sum(1 << k for i, k in enumerate(ks) if mask >> i & 1), len(ok)

tested = {}
stats = Counter()
partial = []
while True:
    choices = [(s.bit_count(), -ell, s) for ell, band in bands.items()
               if (s := band & free) and tested.get(ell) != s]
    if not choices:
        break
    m, neg, s = min(choices)
    if m > 20:
        break
    ell = -neg
    kept, count = allowed_layers(ell, s)
    assert kept & ~s == 0
    tested[ell] = s
    stats[m] += 1
    if count > 1:
        partial.append((ell, m, count, kept.bit_count()))
    free &= ~(s ^ kept)

pending = sorted((s.bit_count(), ell) for ell, b in bands.items()
                 if (s := b & free) and tested.get(ell) != s)
print("remaining lower-index intervals, inclusive:", runs(free))
print("remaining pairs:", free.bit_count(), "join passes by pair count:", sorted(stats.items()))
print("passes allowing a nonzero subset:", partial)
print("smallest pending joins (pairs, prime):", pending[:12])
```
