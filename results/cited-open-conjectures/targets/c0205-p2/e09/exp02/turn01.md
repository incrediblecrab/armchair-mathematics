```python
from collections import Counter
from itertools import combinations
from random import Random

import numpy as np
from scipy.optimize import linear_sum_assignment

n, k = 22, 4
V = range(n)
hubs = range(4)
edges = [(i, j) for i in V for j in V
         if ((i < 4) != (j < 4)) or (4 <= i < j <= i + 6)]
base = np.eye(n, dtype=bool)
for i, j in edges:
    base[i, j] = True

def critical(B, rd, cd, i, j):
    if rd[i] == 5 or cd[j] == 5:
        return True
    nr, nc = n - cd[j], n - rd[i]
    if 2 + nr + nc < 19:
        return False
    H = B[~B[:, j]][:, ~B[i]]
    a, b = linear_sum_assignment(H, maximize=True)
    return 2 + nr + nc - int(H[a, b].sum()) >= 19

def optimize(B, rd, cd):
    low = np.equal(rd, 5)[:, None] & np.equal(cd, 5)[None, :]
    forced = tuple(h for h in hubs if not critical(B, rd, cd, h, h))
    C = np.where(B, low, 64)
    for h in forced:
        C[h, :] = 64
        C[h, h] = int(low[h, h])
    a, p = linear_sum_assignment(C)
    cost = int(C[a, p].sum())
    assert cost <= int(low.trace()) and all(p[h] == h for h in forced)
    return int(low.trace()), cost, forced, tuple(map(int, p))

def trial(seed, mode):
    rng = Random(seed)
    side = [rng.randrange(2) for _ in V]
    def priority(e):
        i, j = e
        t = rng.random()
        if mode == "uniform":
            return t
        if mode == "hub-first":
            return t + int(i >= 4 and j >= 4)
        if mode == "reset":
            if i < 4:
                return t - (j - 4) / 12
            if j < 4:
                return t - (21 - i) / 12
            return t + 0.25
        if mode == "split":
            return t - 0.9 * (side[i] != side[j])
        raise ValueError(mode)
    order = sorted(edges, key=priority)
    B = base.copy()
    rd = B.sum(1).tolist()
    cd = B.sum(0).tolist()
    for i, j in order:
        if not critical(B, rd, cd, i, j):
            B[i, j] = False
            rd[i] -= 1
            cd[j] -= 1
    return B, optimize(B, rd, cd)

def masks(B, p):
    return tuple(sum(1 << j for j in V if i != j and B[i, p[j]]) for i in V)

full = (1 << n) - 1
cuts = [sum(1 << i for i in s)
        for t in range(4) for s in combinations(V, t)]

def reach(rows, start, live):
    seen = todo = 1 << start
    while todo:
        b = todo & -todo
        new = rows[b.bit_length() - 1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def certify(rows):
    rows = list(rows)
    rev = [sum(1 << i for i in V if rows[i] >> j & 1) for j in V]
    for s in cuts:
        live = full ^ s
        start = (live & -live).bit_length() - 1
        assert reach(rows, start, live) == reach(rev, start, live) == live
    witnesses = []
    for i in V:
        for j in V:
            if not (rows[i] >> j & 1):
                continue
            rows[i] ^= 1 << j
            if rows[i].bit_count() == 3:
                s = rows[i]
            elif rev[j].bit_count() == 4:
                s = rev[j] ^ (1 << i)
            else:
                s = next(s for s in cuts if not (s & ((1 << i) | (1 << j)))
                         and not (reach(rows, i, full ^ s) >> j & 1))
            L = reach(rows, i, full ^ s)
            assert s.bit_count() <= 3 and not (s >> i & 1 or (s | L) >> j & 1)
            rows[i] ^= 1 << j
            witnesses.append((i, j, s))
    both = tuple(i for i in V if rows[i].bit_count() == rev[i].bit_count() == 4)
    return both, witnesses

control = np.eye(n, dtype=bool)
for i, j in edges:
    if (i < 4) != (j < 4):
        control[i, j] = True
co = optimize(control, control.sum(1).tolist(), control.sum(0).tolist())
assert co[:3] == (18, 18, (0, 1, 2, 3))
print("control (original,cost,forced)", co[:3], flush=True)

best = None
best_gain = None
for mode in ("uniform", "hub-first", "reset", "split"):
    joint, forced_hist = Counter(), Counter()
    for seed in range(1536):
        B, (original, cost, forced, p) = trial(seed, mode)
        joint[original, cost] += 1
        forced_hist[len(forced)] += 1
        key = (cost, -original, seed, mode)
        gainkey = (original - cost, -cost)
        if best is None or key < best[0]:
            best = (key, mode, seed, original, cost, forced, p,
                    masks(B, tuple(V)), masks(B, p))
        if best_gain is None or gainkey > best_gain[0]:
            best_gain = (gainkey, mode, seed, original, cost, forced)
        if cost == 0:
            break
    print(mode, "joint (original,cost):count", sorted(joint.items()),
          "forced hub counts", sorted(forced_hist.items()), flush=True)
    if best[4] == 0:
        break

_, mode, seed, original, cost, forced, p, before, after = best
print("best", mode, seed, "original,cost", (original, cost), "forced", forced,
      "matching row->column", p, "original outmasks", before,
      "contracted outmasks", after)
print("largest gain", best_gain)
both, witnesses = certify(after)
assert len(both) == cost
print("best contracted graph: passing deletion sets", len(cuts),
      "arcs with checked unique-crossing witnesses", len(witnesses),
      "(4,4) labels", both)
if cost <= 1:
    print("witnesses (tail,head,separator bitmask)", witnesses)
```
