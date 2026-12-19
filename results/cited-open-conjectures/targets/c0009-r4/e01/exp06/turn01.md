```python
from itertools import product, combinations, accumulate
from functools import lru_cache
from collections import Counter
from math import prod
import numpy as np

def clique_rows(sizes, count):
    n = sum(sizes)
    rows = np.zeros((n, count), dtype=np.uint32)
    start = 0
    for size in sizes:
        end = start + size
        for i in range(start, end):
            rows[i] = (1 << end) - (1 << (i + 1))
        start = end
    return rows

def altmax(rows):
    # For a red outer edge i<j, low-first extends a high-first path
    # (j,k,...) with i<k<j; high-first extends (i,k,...) symmetrically.
    n, count = rows.shape
    col = np.ones((n, count), dtype=np.uint8)
    best = np.ones(count, dtype=np.uint8)
    for i in reversed(range(n - 1)):
        row = np.ones(count, dtype=np.uint8)
        for j in range(i + 1, n):
            edge = (rows[i] & (1 << j)) != 0
            low = np.where(edge, col[j] + 1, 1)
            high = np.where(edge, row + 1, 1)
            np.maximum(row, low, out=row)
            np.maximum(col[j], high, out=col[j])
        np.maximum(best, row, out=best)
    return np.maximum(best, col.max(axis=0))

@lru_cache(None)
def pair(p, q, b, limit):
    offsets = range(1 - p, q)
    intervals = [None] + [(l, h) for l in offsets for h in range(l, q)]
    blue = np.zeros((len(intervals), p), dtype=np.uint32)
    full = (1 << q) - 1
    for k, band in enumerate(intervals):
        for x in range(p):
            mask = sum(1 << y for y in range(q)
                       if band is not None and band[0] <= y-x <= band[1])
            blue[k, x] = mask if b == 3 else full ^ mask
    rows = clique_rows((p, q), len(intervals))
    rows[:p] |= ((full ^ blue) << p).T
    keep = np.flatnonzero(altmax(rows) <= limit)
    blue = blue[keep]
    # Boolean multiplication: image of every possible input subset.
    image = np.zeros((len(keep), 1 << p), dtype=np.uint32)
    for mask in range(1, 1 << p):
        bit = mask & -mask
        image[:, mask] = image[:, mask ^ bit] | blue[:, bit.bit_length()-1]
    return len(intervals), [intervals[k] for k in keep], blue, image

def independent_certificate(sizes, bands, a, b, maximum):
    start = (0, *accumulate(sizes))
    n = start[-1]
    red = [[False]*n for _ in range(n)]
    def mark(i, j):
        red[i][j] = red[j][i] = True
    for lo, hi in zip(start, start[1:]):
        for i, j in combinations(range(lo, hi), 2):
            mark(i, j)
    for t, band in enumerate(bands):
        for x, y in product(range(sizes[t]), range(sizes[t+1])):
            inside = band is not None and band[0] <= y-x <= band[1]
            if inside == (b == 4):
                mark(start[t]+x, start[t+1]+y)
    for path in product(*(range(lo, hi) for lo, hi in zip(start, start[1:]))):
        if all(not red[u][v] for u, v in zip(path, path[1:])):
            mark(path[0], path[-1])
    cycles = sum(all(not red[s[i-1]][s[i]] for i in range(b))
                 for s in combinations(range(n), b))
    counts = {}
    for k in sorted({a, maximum, maximum+1}):
        order = [i//2 if i%2 == 0 else k-1-i//2 for i in range(k)]
        orientations = (order, [k-1-i for i in order])
        edges = [list(zip(o, o[1:])) for o in orientations]
        hits = [0, 0]
        for s in combinations(range(n), k):
            for d, e in enumerate(edges):
                hits[d] += all(red[s[u]][s[v]] for u, v in e)
        counts[k] = tuple(hits)
    assert cycles == 0 and sum(counts[maximum]) and not sum(counts[maximum+1])
    return {"blue_cycle_subsets": cycles, "red_(identity,reflection)": counts}

def search(a, b, n):
    limit = a  # one above the winning maximum, to measure near misses
    compositions = raw = local = closing = 0
    hist = Counter()
    best = limit + 1
    witness = None
    for sizes in product(range(1, a), repeat=b):
        if sum(sizes) != n:
            continue
        compositions += 1
        starts = (0, *accumulate(sizes))
        pairs = [pair(p, q, b, limit) for p, q in zip(sizes, sizes[1:])]
        raw += prod(p[0] for p in pairs)
        dims = tuple(len(p[1]) for p in pairs)
        total = prod(dims)
        local += total
        for lo in range(0, total, 4096):
            ix = list(np.unravel_index(np.arange(lo, min(total, lo+4096)), dims))
            reach = pairs[0][2][ix[0]]
            for d in range(1, b-1):
                reach = pairs[d][3][ix[d][:, None], reach]
            full = (1 << sizes[-1]) - 1
            keep = (np.any(reach != full, axis=1) if sizes[0]+sizes[-1] > limit
                    else np.ones(len(reach), dtype=bool))
            if not np.any(keep):
                continue
            reach = reach[keep]
            ix = [k[keep] for k in ix]
            outer = clique_rows((sizes[0], sizes[-1]), len(reach))
            outer[:sizes[0]] |= (reach << sizes[0]).T
            keep = altmax(outer) <= limit
            if not np.any(keep):
                continue
            reach = reach[keep]
            ix = [k[keep] for k in ix]
            closing += len(reach)
            rows = clique_rows(sizes, len(reach))
            for d in range(b-1):
                cross = ((1 << sizes[d+1])-1) ^ pairs[d][2][ix[d]]
                rows[starts[d]:starts[d+1]] |= (cross << starts[d+1]).T
            rows[:sizes[0]] |= (reach << starts[b-1]).T
            lengths = altmax(rows)
            hist.update(map(int, lengths[lengths <= limit]))
            m = int(lengths.min())
            if m < best:
                k = int(lengths.argmin())
                best = m
                witness = (sizes, tuple(pairs[d][1][ix[d][k]] for d in range(b-1)))
    print((a,b,n), "ordered sizes / parameter tuples / adjacent-pass / closing-pass:",
          (compositions, raw, local, closing), "exact maximum histogram through", limit,
          dict(sorted(hist.items())), flush=True)
    if witness:
        print("best sizes, bands:", witness, "maximum:", best,
              independent_certificate(*witness, a, b, best), flush=True)

search(9, 3, 20)
search(7, 4, 21)
```
