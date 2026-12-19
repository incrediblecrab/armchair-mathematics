```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import comb
import numpy as np

# Cell i represents (i mod 16, floor(i/16)) in the projection.
def image(i, g):
    x, r = i & 15, i >> 4
    if g == 0:
        x += 1
    elif g == 1:
        x *= 3
    elif g == 2:
        x = -x
    elif g == 3:
        x += 2*r
    else:
        r = 1-r
    return (x & 15) + 16*r

# These lift respectively to x+1, 3x, -x, x+2y, and y -> 1-y.
perms = [[image(i, g) for i in range(32)] for g in range(5)]
masks = list(combinations(range(32), 4))
remaining = set(masks)
orbits = []
for H in masks:
    if H not in remaining:
        continue
    remaining.remove(H)
    queue = [H]
    for h in queue:
        for p in perms:
            hh = tuple(sorted(p[i] for i in h))
            if hh in remaining:
                remaining.remove(hh)
                queue.append(hh)
    orbits.append((H, len(queue)))
assert not remaining and sum(w for _, w in orbits) == comb(32, 4)
print("hole masks, orbits:", len(masks), len(orbits), flush=True)

def insert(basis, v):
    while v:
        i = v.bit_length()-1
        if basis[i]:
            v ^= basis[i]
        else:
            basis[i] = v
            return

eight = [(sum(1 << x for x in a), sum(a) & 15)
         for a in combinations(range(16), 8)]

@cache
def row_buckets(holes):
    reps = [None]*16
    diffs = [[0]*16 for _ in range(16)]
    for m, t in eight:
        if m & holes:
            continue
        if reps[t] is None:
            reps[t] = m
        else:
            insert(diffs[t], m ^ reps[t])
    return [(reps[t], tuple(v for v in diffs[t] if v)) for t in range(16)]

def avoiding_lifts(H):
    holes = sum(1 << i for i in H)
    lo, hi = row_buckets(holes & 65535), row_buckets(holes >> 16)
    eq = [0]*32
    for t in range(16):
        a, da = lo[t]
        b, db = hi[-t % 16]
        if a is None or b is None:
            continue
        for v in da:
            insert(eq, v)
        for v in db:
            insert(eq, v << 16)
        insert(eq, a | (b << 16))

    sols = [0]
    for f in range(32):
        if (holes >> f) & 1 or eq[f]:
            continue
        v = 1 << f
        for i, e in enumerate(eq):
            if (v & e).bit_count() & 1:
                v |= 1 << i
        sols += [s ^ v for s in sols]
    cells = [i for i in range(32) if not ((holes >> i) & 1)]
    standard = {
        sum(((a[r >> 4] ^ (s & r & 1)) << r) for r in cells)
        for a in product(range(2), repeat=2) for s in range(2)
    }
    assert len(standard) == 8 and standard.issubset(sols)
    assert len(sols) == 1 << (28-sum(bool(e) for e in eq))
    return cells, sols

neg = (-np.arange(16)) % 16
neg_grid = np.ix_(neg, neg)
expected = [comb(28, j) for j in range(17)]

def core_table(core):
    d = np.zeros((17, 16, 16), dtype=np.int64)
    d[0, 0, 0] = 1
    for x, y in core:
        d[1:] += np.roll(d[:-1], (y, x), axis=(1, 2))
    assert d.sum(axis=(1, 2)).tolist() == expected and d[16, 0, 0] == 0
    return d

def independent_certificate(points):
    assert len(points) == len(set(points)) == 33
    d = [Counter() for _ in range(17)]
    d[0][0, 0] = 1
    for m, (x, y) in enumerate(points, 1):
        for j in range(min(m, 16), 0, -1):
            for (u, v), count in d[j-1].items():
                d[j][(u+x) % 16, (v+y) % 16] += count
    assert sum(d[16].values()) == comb(33, 16)
    return d[16][0, 0]

def extensions(core, d):
    # A packed subset has length at bit 10, y at bit 5, x at bit 0.
    # The intervening spare bits absorb carries before the mask is applied.
    keep = (7 << 10) | (15 << 5) | 15
    ok = bytearray(6 << 10)
    for k in range(1, 6):
        a = d[16-k][neg_grid] == 0
        for y in range(16):
            start = (k << 10) | (y << 5)
            ok[start:start+16] = a[y].tobytes()
    used = set(core)
    candidates = []
    for y, x in product(range(16), repeat=2):
        p = (1 << 10) | (y << 5) | x
        if (x, y) not in used and ok[p]:
            candidates.append(p)

    counts = [1, 0, 0, 0, 0, 0]
    chosen = []
    def visit(start, sums):
        for i in range(start, len(candidates)):
            p = candidates[i]
            new = tuple((q+p) & keep for q in sums)
            if not all(ok[q] for q in new):
                continue
            chosen.append(p)
            k = len(chosen)
            counts[k] += 1
            if k == 5:
                points = sorted(core + [(q & 15, (q >> 5) & 15) for q in chosen])
                cert = independent_certificate(points)
                print("33 distinct points:", points, "independent D16(0,0):", cert,
                      flush=True)
                assert cert == 0
                raise SystemExit
            visit(i+1, sums+new)
            chosen.pop()
    visit(0, (0,))
    return counts

ranks = Counter()
by_split = defaultdict(lambda: [0]*8)
executed = [0]*6
weighted = [0]*6
for H, weight in orbits:
    h0 = sum(i < 16 for i in H)
    split = tuple(sorted((h0, 4-h0)))
    stats = by_split[split]
    stats[0] += 1
    stats[1] += weight
    cells, sols = avoiding_lifts(H)
    ranks[28-(len(sols).bit_length()-1)] += weight
    for z in sols:
        core = [(i & 15, (i >> 4) + 8*((z >> i) & 1)) for i in cells]
        counts = extensions(core, core_table(core))
        for k, c in enumerate(counts):
            executed[k] += c
            weighted[k] += weight*c
            stats[2+k] += weight*c

print("constraint rank -> labeled hole masks:", sorted(ranks.items()))
print("hole split: orbit reps, labeled masks, weighted core-extension incidences k=0..5")
for split, stats in sorted(by_split.items()):
    print(split, stats)
print("actually enumerated incidences k=0..5:", executed)
print("all labeled incidences k=0..5:", weighted)
print("completed projected-family search", flush=True)
```
