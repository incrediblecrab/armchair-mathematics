```python
import os
import time
import itertools as it
import pickle
from collections import Counter
from functools import lru_cache, reduce
from operator import and_
import numpy as np

work = "/home/runner/work/_temp/w/oct_tree_xqsusrkg"
g = np.load(os.path.join(work, "geometry.npz"))
centers = g["centers"].tolist()
S = g["S"].tolist()
O = g["O"]
reps = g["reps"].tolist()
sp, op = g["sigperm"].tolist(), g["orbperm"].tolist()
free = list(map(int, g["U"]))
history = np.load(os.path.join(work, "history.npy"))
kernel = list(map(int, history[-1]))
active = sorted({s for row in S for s in row})
powers = np.left_shift(np.uint64(1), np.arange(35, dtype=np.uint64))

@lru_cache(None)
def tables(m):
    ok = np.array([(m >> r) & 1 for r in range(35)], dtype=np.uint64)[O]
    return tuple((np.moveaxis(ok, j, -1) @ powers).tolist() for j in range(3))

@lru_cache(None)
def roots(m):
    return [(1 << r, *v) for r, v in enumerate(reps) if (m >> r) & 1]

@lru_cache(None)
def permute(m, pi):
    return sum(1 << op[pi][r] for r in range(35) if (m >> r) & 1)

def project(P, candidates):
    # Independent order of elimination: choose opposite z, then y, then
    # intersect four exact bitsets for the last vertex x.
    X, Y, Z = P[1][0], P[2][1], P[4][2]
    XY, XZ, YZ, XYZ = P[3][0], P[5][0], P[6][1], P[7][0]
    out = 0
    for bit, a, b, c in roots(candidates):
        xs, ys, zs = X[b][c], Y[a][c], Z[a][b]
        if not (xs and ys):
            continue
        while zs:
            lz = zs & -zs
            zs -= lz
            z = lz.bit_length() - 1
            xx, yy = xs & XZ[b][z], ys & YZ[a][z]
            if not xx:
                continue
            while yy:
                ly = yy & -yy
                yy -= ly
                y = ly.bit_length() - 1
                if xx & XY[y][c] & XYZ[y][z]:
                    out |= bit
                    break
            if out & bit:
                break
    return out

nchecks = 0
for row in S:
    T = [tables(kernel[s]) for s in row]
    for f, s in enumerate(row):
        assert project([T[f ^ j] for j in range(8)], kernel[s]) == kernel[s]
        nchecks += kernel[s].bit_count()
for s in active:
    for pi in range(6):
        assert permute(kernel[s], pi) == kernel[sp[pi][s]]
print("independent fixed-point verification:",
      8 * len(S), "rooted centers,", nchecks, "prescribed root-orbit extensions",
      flush=True)
print("canonical kernel (d01,d02,d12,mask):",
      [(s & 3, (s >> 2) & 3, s >> 4, hex(kernel[s])) for s in active
       if (s & 3) <= ((s >> 2) & 3) <= (s >> 4)], flush=True)

# Compute the actual realizable antichain as well. A missing child can
# be filled by a leaf, so it is enough to use all seven slots when looking
# for new minimal tables. Retain the single-block cases separately.
prev = {s: set() for s in active}
witness = {}
for s, m, i, f, pi in np.load(os.path.join(work, "base_min.npy")).tolist():
    prev[s].add(m)
    witness[s, m] = (centers[i], f, pi, ())
assert all(kernel[s] & m == kernel[s] for s in active for m in prev[s])

started = time.monotonic()
for depth in it.count(2):
    now = {s: ms.copy() for s, ms in prev.items()}
    meet = {s: reduce(and_, ms) for s, ms in prev.items()}
    choices = {s: sorted(ms, key=lambda m: (m.bit_count(), m))
               for s, ms in prev.items()}
    count = Counter()
    for i, row in enumerate(S):
        for f, s in enumerate(row):
            if kernel[s] in now[s]:
                continue
            sigs = [row[f ^ j] for j in range(8)]
            kids = [meet[t] for t in sigs]
            P = [tables(m) for m in kids]
            order = sorted((j for j in range(1, 8) if len(choices[sigs[j]]) > 1),
                           key=lambda j: len(choices[sigs[j]]))
            def visit(h, lower):
                count["partial projections"] += 1
                # Every concrete completion contains this projection using
                # child intersections. Once dominated, the branch is settled.
                m = lower | project(P, free[s] & ~lower)
                if any((v & m) == v for v in now[s]):
                    return
                if h == len(order):
                    count["new constructions"] += 1
                    for pi in range(6):
                        t, v = sp[pi][s], permute(m, pi)
                        if any((u & v) == u for u in now[t]):
                            continue
                        now[t] = {u for u in now[t] if (v & u) != v} | {v}
                        witness[t, v] = (centers[i], f, pi, tuple(kids[1:]))
                    return
                j = order[h]
                for v in choices[sigs[j]]:
                    kids[j], P[j] = v, tables(v)
                    visit(h + 1, m)
                kids[j], P[j] = meet[sigs[j]], tables(meet[sigs[j]])
            visit(0, kernel[s])
    added = sum(len(now[s] - prev[s]) for s in active)
    removed = sum(len(prev[s] - now[s]) for s in active)
    print("depth", depth, "minimal tables", sum(map(len, now.values())),
          "added", added, "removed", removed,
          "multiplicities", sorted(Counter(map(len, now.values())).items()),
          dict(count), "seconds", round(time.monotonic() - started, 2), flush=True)
    with open(os.path.join(work, "realizable_closure.pkl"), "wb") as file:
        pickle.dump((depth, now, witness), file)
    if now == prev:
        print("EXACT ANTICHAIN FIXED; empty tables:",
              sum(0 in ms for ms in now.values()),
              "minimal-table size distribution:",
              sorted(Counter(m.bit_count() for ms in now.values() for m in ms).items()),
              "signatures where the common kernel is itself realizable:",
              sum(kernel[s] in now[s] for s in active), flush=True)
        break
    prev = now
```
