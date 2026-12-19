```python
import os
import random
import tempfile
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import numpy as np

M = 208012
E = (1 << 15) - 1
out = Path(tempfile.mkdtemp(prefix="kalai15-", dir="."))
rng = random.Random(15039116)
print("artifact directory:", out, flush=True)

# Bit 15*(d-2)+i is the chord from i to i+d clockwise, d=2,...,7.
def chord(i, j):
    d = (j - i) % 15
    if d > 7:
        i, d = j, 15 - d
    assert 2 <= d <= 7
    return 1 << (15 * (d - 2) + i)

@lru_cache(None)
def triang(i, j):
    if j - i <= 2:
        return (0,)
    ans = []
    for k in range(i + 1, j):
        b = (chord(i, k) if k > i + 1 else 0) | (chord(k, j) if j > k + 1 else 0)
        ans.extend(b | x | y for x in triang(i, k) for y in triang(k, j))
    return ans

unseen = set(triang(0, 14))
triang.cache_clear()
assert len(unseen) == 742900
top = sum(1 << (15 * d + 14) for d in range(6))
refl = [chord((-i) % 15, (-i-d) % 15) for d in range(2, 8) for i in range(15)]

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def orbit(x):
    y = sum(refl[c] for c in bits(x))
    g = []
    for z in (x, y):
        for _ in range(15):
            g.append(z)
            z = ((z & ~top) << 1) | ((z & top) >> 14)
    return list(dict.fromkeys(g))

rep = []
while unseen:
    t = unseen.pop()
    g = orbit(t)
    assert all(x == t or x in unseen for x in g)
    unseen.difference_update(g)
    rep.append(min(g))
del unseen
rep.sort(key=lambda x: ((x & E).bit_count(), x))
ears = [(x & E).bit_count() for x in rep]
X, start = [], [0]
for x in rep:
    X.extend(orbit(x))
    start.append(len(X))
size = np.diff(start)
owner = np.repeat(np.arange(len(rep), dtype=np.int32), size)
assert len(X) == 742900 and all(x.bit_count() == 12 for x in X)
L = (1 << 64) - 1
limbs = np.empty((len(X), 2), dtype="<u8")
limbs[:, 0] = [x & L for x in X]
limbs[:, 1] = [x >> 64 for x in X]
np.savez(out / "universe.npz", masks=limbs, starts=np.array(start, dtype="<i4"),
         ears=np.array(ears, dtype="u1"))
print("ear count -> (orbits, triangulations):",
      {e: (ears.count(e), sum(int(s) for s, k in zip(size, ears) if k == e))
       for e in sorted(set(ears))}, flush=True)

# Exact obstruction before any peeling. A bin containing F_0 has at most
# one partner: all its possible partners contain the very same ear.
fan = sum(chord(0, j) for j in range(2, 14))
tip0 = chord(14, 1)
assert all(bool(x & tip0) == (not bool(x & fan)) for x in X)
assert sum(bool(x & tip0) for x in X) == M
assert len(orbit(fan)) == 15 and max(ears) == 7
# Count ear incidences, plus 11/2 for each fan. Each bin scores <=15:
# no fan: <=15; one fan: <=2+7+11/2; two fans: 4+11.
inc = sum(int(s) * e for s, e in zip(size, ears))
assert inc == 15 * M
print("unpeeled fractional cost lower bound:", (inc + 15 * Fraction(11, 2)) / 15,
      "; no anchor removed", flush=True)

# Index all orientations in small blocks. Taking one member reserves its
# entire orbit, to be covered by averaging the final bin over D_15.
active = {e: [] for e in range(2, 8)}
rows, live, base, width, block_of, groupmask = [], [], [], [], [], []
a = 0
while a < len(rep):
    e = ears[a]
    b = a + 1
    while b < min(len(rep), a + 48) and ears[b] == e:
        b += 1
    h = len(rows)
    lo, hi = start[a], start[b]
    sub = limbs[lo:hi]
    rows.append([int.from_bytes(np.packbits(
        ((sub[:, c // 64] >> (c % 64)) & 1).astype("u1"), bitorder="little"
    ).tobytes(), "little") for c in range(90)])
    live.append((1 << (hi - lo)) - 1)
    base.append(lo)
    width.append(hi - lo)
    active[e].append(h)
    for o in range(a, b):
        block_of.append(h)
        groupmask.append(((1 << int(size[o])) - 1) << (start[o] - lo))
    a = b

indep = [0] * (1 << 15)
for m in range(1, 1 << 15):
    p = m & -m
    j = p.bit_length() - 1
    indep[m] = max(indep[m ^ p], 1 + indep[m & ~(p | (1 << ((j-1) % 15))
                                                       | (1 << ((j+1) % 15)))])

def pick(levels, used, probes=None):
    cols = list(bits(used))
    maxe = indep[E & ~used]
    for e in levels:
        H = active[e]
        if e > maxe or not H:
            continue
        r = rng.randrange(len(H))
        for t in range(len(H) if probes is None else min(probes, len(H))):
            h = H[(r + t) % len(H)]
            v = live[h]
            for c in cols:
                v &= ~rows[h][c]
                if not v:
                    break
            if v:
                cut = rng.randrange(width[h])
                tail = (v >> cut) << cut
                z = tail or v
                return base[h] + (z & -z).bit_length() - 1
    return None

def take(i):
    o = int(owner[i])
    h = block_of[o]
    assert live[h] & groupmask[o] == groupmask[o]
    live[h] ^= groupmask[o]
    if not live[h]:
        active[ears[o]].remove(h)

def restore(i):
    o = int(owner[i])
    h = block_of[o]
    assert not (live[h] & groupmask[o])
    if not live[h]:
        active[ears[o]].append(h)
    live[h] |= groupmask[o]

def weight(B):
    return max(int(size[owner[i]]) for i in B)

def union(B):
    u = 0
    for i in B:
        assert not (u & X[i])
        u |= X[i]
    return u

# Build one full cover, prioritizing >=4 ears. A budget prefix will identify
# prospective anchors; missing from this prefix does NOT certify removal.
high = []
levels = (7, 6, 5, 4)
while True:
    i = pick(levels, 0)
    if i is None:
        break
    take(i)
    B = [i]
    e = ears[owner[i]]
    for _ in range(7):
        j = pick(range(min(7, 11 - e), 3, -1), X[i], 10)
        if j is None:
            break
        take(j)
        k = pick(levels, X[i] | X[j], 18)
        if k is not None:
            take(k)
            B += [j, k]
            break
        restore(j)
    if len(B) == 1:
        j = pick(levels, X[i])
        if j is not None:
            take(j)
            B.append(j)
    high.append(B)
print(">=4-ear subcover before attachments: cost", sum(map(weight, high)),
      "bin sizes", dict(sorted(Counter(map(len, high)).items())), flush=True)

high.sort(key=lambda B: (indep[E & ~union(B)], tuple(B)))
for B in high:
    u = union(B)
    while True:
        j = pick((3, 2), u)
        if j is None:
            break
        take(j)
        B.append(j)
        u |= X[j]

low = []
while True:
    i = pick((3, 2), 0)
    if i is None:
        break
    take(i)
    B, u = [i], X[i]
    while True:
        j = pick((3, 2), u)
        if j is None:
            break
        take(j)
        B.append(j)
        u |= X[j]
    low.append(B)
low.sort(key=lambda B: (-Fraction(sum(3 if ears[owner[i]] == 3 else 1 for i in B),
                                  weight(B)), tuple(B)))
bins = high + low
w = np.array([weight(B) for B in bins], dtype="<i4")
ids = np.full((len(bins), max(map(len, bins))), -1, dtype="<i4")
covered = np.zeros(len(rep), dtype=np.int32)
budget_cov = np.zeros_like(covered)
chosen = np.zeros(len(bins), dtype=bool)
spent = 0
for z, B in enumerate(bins):
    assert union(B).bit_count() == 12 * len(B)
    ids[z, :len(B)] = B
    os_ = [int(owner[i]) for i in B]
    assert len(set(os_)) == len(B) and not any(covered[o] for o in os_)
    covered[os_] += w[z]
    if spent + int(w[z]) <= M:
        chosen[z] = True
        spent += int(w[z])
        budget_cov[os_] += w[z]
assert np.all(covered >= size)
pending = np.flatnonzero(budget_cov < size)
assert np.all(budget_cov[pending] == 0)
np.savez(out / "cover.npz", bins=ids, weights=w, denominator=np.int32(1),
         budget_selection=chosen, prospective_anchors=pending.astype("<i4"),
         certified_anchor_order=np.empty(0, dtype="<i4"))
print("verified full averaged cover: cost", int(w.sum()), "D=1; bin sizes",
      dict(sorted(Counter(map(len, bins)).items())))
print("cost of bins touching >=4-ear orbits after attachments:", int(w[:len(high)].sum()))
print("budget subcover: cost", spent, "; pending ear count -> (orbits, triangulations):",
      {e: (sum(ears[o] == e for o in pending),
           sum(int(size[o]) for o in pending if ears[o] == e))
       for e in sorted({ears[o] for o in pending})})
print("fan orbit ID:", rep.index(min(orbit(fan))),
      "; first pending orbit IDs:", pending[:20].tolist(),
      "; certified removals: 0", flush=True)
```
