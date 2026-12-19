```python
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np

start = monotonic()
def red(x, y):
    return not 4 <= abs(int(x) - int(y)) <= 7

def exact(w):
    # F starts at the left endpoint, R at the right. Once the outer
    # edge is used, the next edge keeps its inner traversal's start.
    n = len(w)
    col = [1] * n
    fmax = rmax = 1
    for i in range(n - 1, -1, -1):
        row = 1
        for j in range(i + 1, n):
            if red(w[i], w[j]):
                f, r = 1 + col[j], 1 + row
                row, col[j] = max(row, f), max(col[j], r)
                fmax, rmax = max(fmax, f), max(rmax, r)
    return fmax, rmax

def definition(w):
    ans = [1, 1]
    for k in range(2, len(w) + 1):
        ranks = [h // 2 if h % 2 == 0 else k - 1 - h // 2 for h in range(k)]
        for s in combinations(range(len(w)), k):
            for d, order in enumerate((ranks, [k - 1 - x for x in ranks])):
                if all(red(w[s[x]], w[s[y]]) for x, y in zip(order, order[1:])):
                    ans[d] = k
    return tuple(ans)

rng = np.random.default_rng(47054)
for _ in range(64):
    w = rng.integers(11, size=9).tolist()
    assert exact(w) == definition(w)

blue = [(i, j) for i, j in combinations(range(11), 2) if not red(i, j)]
tri = sum(not any(red(x, y) for x, y in combinations(t, 2))
          for t in combinations(range(11), 3))
print("quotient edges, triangles:", len(blue), tri)
print("expanded edges, required edges:", 144 * len(blue), comb(132-54+2, 2))
print("single natural cyclic list F,R:", exact(list(range(11))))
# Uniformly inflating every selected run t times preserves a red traversal:
# its cross-run rank pairs are still exactly the original path edges.
# Thus a base maximum >=11 rules out even independently chosen splits
# 5+7, 6+6, 7+5 at all eleven sites at once (11*5 >= 54).
print("all equal 6+6, arbitrary order: base blue edges vs bound for avoiding 10:",
      4 * len(blue), comb(22-10+2, 2), flush=True)

M = comb(22, 11)
def choices():
    x = (1 << 11) - 1
    for _ in range(M):
        yield x
        u = x & -x
        v = x + u
        x = v | ((v ^ x) // u >> 2)

masks = np.fromiter(choices(), dtype=np.uint32, count=M)
layout = np.empty((22, M), dtype=np.int8)
used = np.zeros(M, dtype=np.int8)
for i in range(22):
    take = ((masks >> i) & 1).astype(np.int8)
    layout[i] = np.where(take, used, 11 + i - used)
    used += take
assert np.all(used == 11)

def batch(w):
    n, size = w.shape
    cols = np.ones((n, size), dtype=np.uint8)
    fm = np.ones(size, dtype=np.uint8)
    for i in range(n - 2, -1, -1):
        row = np.ones(size, dtype=np.uint8)
        for j in range(i + 1, n):
            delta = np.abs(w[i] - w[j])
            ok = (delta < 4) | (delta > 7)
            f = (cols[j] + 1) * ok
            r = (row + 1) * ok
            np.maximum(row, f, out=row)
            np.maximum(cols[j], r, out=cols[j])
        np.maximum(fm, row, out=fm)
    return np.maximum(fm, cols.max(axis=0))

# First list 0,1,...,10; second list d,d+e,...,d+10e modulo 11.
# For e=+1 exchanging streams and translating identifies d with -d.
# For e=-1 reversing the full word and relabeling x -> -1-x identifies
# d with -2-d. Both symmetries preserve the reflective maximum.
phases = [(d, e) for e in (1, -1) for d in range(11)
          if d <= ((-d if e == 1 else -2-d) % 11)]
for d, e in phases:
    lookup = np.array(list(range(11)) + [(d+e*j) % 11 for j in range(11)],
                      dtype=np.int8)
    hist = np.zeros(23, dtype=np.int64)
    best = 23
    checked = 0
    for lo in range(0, M, 8192):
        hi = min(lo + 8192, M)
        w = lookup[layout[:, lo:hi]]
        score = batch(w)
        if lo == 0:
            assert all(int(score[j]) == max(exact(w[:, j])) for j in (0, 7, 101))
        hist += np.bincount(score, minlength=23)
        low = int(score.min())
        if low < best:
            j = int(score.argmin())
            best, example = low, w[:, j].tolist()
        checked = hi
        if monotonic() - start > 240:
            break
    assert max(exact(example)) == best and int(hist.sum()) == checked
    print("phase", (d, e), "checked", checked, "of", M,
          "base maximum histogram", {k:int(h) for k,h in enumerate(hist) if h},
          "minimizer", example, "6+6 expanded F,R",
          exact([x for x in example for _ in range(6)]), flush=True)
    if monotonic() - start > 240:
        break
```
