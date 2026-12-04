```python
from itertools import product, combinations
import numpy as np

sign = np.array([-1 if c == "-" else 1 for c in "--++-++-+-"], dtype=np.int16)
base = np.array(list(product((1, 2, 3), repeat=10)), dtype=np.int16) * sign
full = 1023

def bitcols(f):
    b = np.packbits(f.T, axis=1, bitorder="little")
    return [int.from_bytes(row.tobytes(), "little") for row in b]

def minimal_rows(rows):
    # Replacing a row by one with fewer passing masks cannot create a split.
    f = np.empty((len(rows), 1024), dtype=bool)
    for lo in range(0, len(rows), 256):
        r = rows[lo:lo+256]
        h = np.zeros((len(r), 1), dtype=np.int16)
        repair = h.copy()
        ok = np.ones_like(h, dtype=bool)
        total = np.zeros_like(h)
        for t in range(10):
            q = r[:, t:t+1]
            total += q
            h = np.concatenate((h, h+q), axis=1)
            repair = np.concatenate((np.maximum(repair, q), np.maximum(repair, -q)), axis=1)
            ok = np.tile(ok, (1, 2)) & (4*(h+repair) >= total)
        f[lo:lo+len(r)] = ok
    order = np.argsort(f.sum(axis=1), kind="stable")
    f = f[order]
    col = bitcols(f)
    live = (1 << len(f)) - 1
    reps = []
    while live:
        j = (live & -live).bit_length()-1
        reps.append(j)
        supersets = live
        for k in np.flatnonzero(f[j]):
            supersets &= col[k]
        assert supersets & (1 << j)
        live ^= supersets
    return rows[order[reps]], f[reps]

def small_profiles(a):
    a = np.unique(a)
    out = []
    while a.size:
        x = a[0]
        out.append(int(x))
        a = a[(a & x) != x]
    return out

subs = []
for s in range(1024):
    a = [0]
    for j in range(10):
        if s & (1 << j):
            a += [v | (1 << j) for v in a]
    subs.append(a)

def universal_unions(f):
    out = []
    for s, sub in enumerate(subs):
        k = s.bit_count()
        if not 4 <= k <= 6:
            continue
        w = len(sub)
        packed = np.packbits(f[:, sub], axis=1, bitorder="little")
        P = small_profiles(np.frombuffer(packed.tobytes(), dtype=f"<u{w//8}"))
        Q = [int(f"{x:0{w}b}"[::-1], 2) for x in P]
        if all(x & y for x in P for y in Q):
            out.append(s)
    return out

def lower_bound(rows, f, universal):
    # Only the left pair needs a union split that works for all rows.
    # For the right pair the choice of union may depend on both actual rows.
    col = bitcols(f)
    L = len(f)
    pending = [np.arange(L)[np.lexsort(rows.T[::-1])]]
    leaves = []
    root = None
    worst = None
    while pending:
        inds = pending.pop()
        common = f[inds].all(axis=0)
        counts = np.zeros(L, dtype=np.int16)
        for left_union in universal:
            s = full ^ left_union
            cover = 0
            for x in subs[s]:
                if common[x]:
                    cover |= col[s ^ x]
            b = cover.to_bytes((L+7)//8, "little")
            counts += np.unpackbits(np.frombuffer(b, dtype=np.uint8), bitorder="little")[:L]
        minimum = int(counts.min())
        if root is None:
            root = minimum
        if minimum >= 8 or len(inds) == 1:
            leaves.append(minimum)
            if worst is None or minimum < worst[0]:
                worst = (minimum, len(inds), rows[inds[0]].tolist(), rows[counts.argmin()].tolist())
        else:
            mid = len(inds)//2
            pending.extend([inds[:mid], inds[mid:]])
    return root, len(leaves), min(leaves), worst

for flip in (False, True):
    rows = base.copy()
    if flip:
        rows[:, 5] *= -1
    reps, f = minimal_rows(rows)
    print("column six", "-" if flip else "+", "rows", len(rows),
          "distinct inclusion-minimal fair-mask profiles", len(reps),
          "range of profile sizes", (int(f.sum(1).min()), int(f.sum(1).max())), flush=True)
    U = universal_unions(f)
    print("universally splittable unions by size", [sum(s.bit_count()==k for s in U) for k in (4,5,6)])
    root, leaves, lb, worst = lower_bound(reps, f, U)
    print("same-sign quartet: unsplit root bound", root, "terminal groups", leaves,
          "certified compatible-union lower bound", lb, "weakest leaf", worst, flush=True)
```
