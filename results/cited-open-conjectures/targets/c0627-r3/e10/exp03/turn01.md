```python
from itertools import combinations
from collections import defaultdict
from math import comb
import numpy as np

G = (4,) * 6
O = (0,) * 6
E = [tuple(int(i == j) for j in range(6)) for i in range(6)]
large = [O] + E[:5]

def start(cap):
    a = np.zeros((cap + 1,) + G, dtype=np.int64)
    a[(0,) + O] = 1
    return a

def shift(a, v, offset):
    axes = tuple(i + offset for i, x in enumerate(v) if x)
    return np.roll(a, tuple(x for x in v if x), axis=axes) if axes else a.copy()

def add(a, v):
    a[1:] += shift(a[:-1], v, 1)

def layer_stats(a):
    n = int(a[(28,) + O])
    b = a[24]
    assert int(b.sum()) == comb(45, 24) and int(a[28].sum()) == comb(45, 28)
    return n, int(b.min()), int(np.count_nonzero(b == 0))

# Three fixed copies at all seven sites. Each heavy site has four more,
# either all unchanged or shifted one apiece by the four indicated directions.
base = start(28)
for g in large + [E[5]]:
    for _ in range(3):
        add(base, g)

control = base.copy()
for g in large:
    for _ in range(4):
        add(control, g)
print("control (N28, min N24, holes24):", layer_stats(control), flush=True)

stats = defaultdict(list)
winners = []
def visit(i, mask, a, D):
    if i == 6:
        if mask:
            n, low, holes = layer_stats(a)
            stats[mask.bit_count()].append((n, low, holes, D, mask))
            if n == 0 and holes:
                t = tuple(map(int, np.argwhere(a[24] == 0)[0]))
                winners.append((D, mask, t))
        return
    g = large[i]
    plain = a.copy()
    for _ in range(4):
        add(plain, g)
    visit(i + 1, mask, plain, D)
    moved = a.copy()
    for d in D:
        j = (i + d) % 6
        v = list(g)
        v[j] = (v[j] + 2) % 4
        add(moved, v)
    visit(i + 1, mask | (1 << i), moved, D)

for D in combinations(range(6), 4):
    visit(0, 0, base, D)
assert sum(map(len, stats.values())) == 945
print("selected, cases, N28=0, nonfull24, both, N28 range, min_t N24 range, max holes24")
for h, rows in sorted(stats.items()):
    print(h, len(rows), sum(n == 0 for n, *_ in rows),
          sum(v > 0 for _, _, v, *_ in rows),
          sum(n == 0 and v > 0 for n, _, v, *_ in rows),
          (min(r[0] for r in rows), max(r[0] for r in rows)),
          (min(r[1] for r in rows), max(r[1] for r in rows)), max(r[2] for r in rows))
best = min((n + low, n, low, D, mask)
           for rows in stats.values() for n, low, holes, D, mask in rows)
print("minimum full 49-term coefficient (total,N28,minN24,D,mask):", best)
print("frame survivors (count, first):", len(winners), winners[:1], flush=True)

# Compare two explicit choices for the otherwise unspecified six Boolean pairs.
# Compute every indexed layer, then test every possible first added inner term.
for name, reps in [("affine-frame", large), ("unit", E)]:
    s = start(32)
    for v, m in zip(reps, (3, 3, 3, 3, 2, 2)):
        for w in (v, tuple(1 - x for x in v)):
            for _ in range(m):
                add(s, w)
    assert int(s[(32,) + O]) == 1
    assert all(int(s[k].sum()) == comb(32, k) for k in range(33))
    neg = np.ix_(*([[0, 3, 2, 1]] * 6))
    assert np.array_equal(s[24], s[8][neg])
    holes = [int(np.count_nonzero(row == 0)) for row in s]
    print(name, "seed N28, holes by layer 0..16:", int(s[(28,) + O]), holes[:17])
    left24, left23 = s[24] == 0, s[23] == 0
    survivors = []
    for x in np.ndindex(G):
        if s[(28,) + O] or s[(27,) + tuple(-i % 4 for i in x)]:
            continue
        missing = int(np.count_nonzero(left24 & shift(left23, x, 0)))
        if missing:
            survivors.append((missing, x))
    print(name, "length-33 surviving additions, min/max remaining holes:",
          len(survivors), (min(survivors), max(survivors)) if survivors else None,
          flush=True)
```
