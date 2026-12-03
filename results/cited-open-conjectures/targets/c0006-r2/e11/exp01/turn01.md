```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import combinations
from math import comb
import hashlib
import numpy as np

def dyck(w):
    h = 0
    for i in range(16):
        h += 1 if (w >> i) & 1 else -1
        if h < 0:
            return False
    return h == 0

def longest_left(B):
    # Before processing span d, row[i] and col[j] contain the best
    # left- and right-starting paths, respectively, of smaller span.
    m, n, _ = B.shape
    row = np.ones((m, n), dtype=np.int8)
    col = row.copy()
    for d in range(1, n):
        i = np.arange(n-d)
        j = i+d
        edge = B[:, i, j]
        L = edge * (1 + col[:, j])
        Q = edge * (1 + row[:, i])
        row[:, i] = np.maximum(row[:, i], L)
        col[:, j] = np.maximum(col[:, j], Q)
    return row.max(axis=1)

words = np.array([w for w in range(1 << 16) if w.bit_count() == 8 and dyck(w)],
                 dtype=np.int32)
assert len(words) == 1430
src = ((words[:, None] >> np.arange(16)) & 1).astype(bool)

# Cyclic IDs are 0=v followed clockwise by neighbours 1,...,16.
# Set all permitted internal edges red, so only forced edges are blue.
B = np.zeros((len(words), 17, 17), dtype=bool)
for i, j in combinations(range(1, 17), 2):
    B[:, i, j] = B[:, j, i] = ~(src[:, i-1] & ~src[:, j-1])

# A direct definition-based oracle verifies orientation and the DP
# threshold on representative rotated neighbourhoods.
ap = (0, 8, 1, 7, 2, 6, 3, 5, 4)
subsets = np.array(list(combinations(range(16), 9)), dtype=np.int8)[:, ap]
for idx in (0, 1, 22, 107, 401, 903, 1429):
    for cut in (0, 1, 5, 8, 15):
        order = 1 + (np.arange(16) + cut) % 16
        b = B[idx][np.ix_(order, order)]
        direct = np.any(np.all(b[subsets[:, :-1], subsets[:, 1:]], axis=1))
        assert direct == (longest_left(b[None])[0] >= 9)

cuts = []
for cut in range(16):
    order = 1 + (np.arange(16) + cut) % 16
    keep = longest_left(B[:, order][:, :, order]) < 9
    cuts.append(np.flatnonzero(keep))
print("word/cuts tested:", 16*len(words), "surviving by cut:", list(map(len, cuts)),
      "total:", sum(map(len, cuts)), flush=True)

base_rows = []
arc_rows = []
for a in range(17):
    # With cut zero the anchor may be first OR last; all other cuts
    # determine its unique internal position in the linear base order.
    order = (np.arange(17) + a) % 17
    cut = (a-1) % 16 if a else 0
    ids = cuts[cut]
    base = B[ids][:, order][:, :, order]
    assert np.all(longest_left(base) < 9)
    base_rows.extend((int(words[t]), a) for t in ids)

    for g in range(18):
        # Insert outsider x at linear slot g. Its clockwise predecessor
        # has ID h, so the two open arcs contain IDs 1..h and h+1..16.
        h = int(order[(g-1) % 17])
        old = np.arange(17) + (np.arange(17) >= g)
        bx = np.zeros((len(ids), 18, 18), dtype=bool)
        bx[:, old[:, None], old] = base
        for side in (0, 1):
            allowed = (order != 0) & ((order <= h) if side == 0 else (order > h))
            bx[:, g, old] = bx[:, old, g] = ~allowed
            ok = np.flatnonzero(longest_left(bx) < 9)
            arc_rows.extend((int(words[ids[t]]), a, g, side, h) for t in ok)

base_rows = np.asarray(base_rows, dtype=np.int32).reshape(-1, 2)
arc_rows = np.asarray(arc_rows, dtype=np.int32).reshape(-1, 5)
live = set(map(tuple, arc_rows[:, :2].tolist()))
print("linear anchored bases:", len(base_rows),
      "with any feasible outsider:", len(live),
      "feasible (base,slot,arc) triples:", len(arc_rows))
print("by first cyclic ID: ID, surviving bases, bases admitting x, slot/arcs")
for a in range(17):
    print(a, int(np.sum(base_rows[:, 1] == a)), sum(r == a for _, r in live),
          int(np.sum(arc_rows[:, 1] == a)))
out = Path(mkdtemp(prefix="mc4-ap9-anchor-"))
np.savez_compressed(out/"branches.npz", bases=base_rows, arcs=arc_rows)
print("branch file:", out/"branches.npz")
print("SHA256 of little-endian int32 base rows then arc rows:",
      hashlib.sha256(base_rows.astype("<i4").tobytes() +
                     arc_rows.astype("<i4").tobytes()).hexdigest())
```
