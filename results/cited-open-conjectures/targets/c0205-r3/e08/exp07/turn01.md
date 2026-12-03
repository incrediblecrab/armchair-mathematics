```python
import itertools
import random
import time
from collections import Counter
from functools import lru_cache

import numpy as np

start = time.monotonic()
rng = random.Random(261014979)
F = [(0, 0), (1, 0), (1, 1), (2, 2), (3, 2), (3, 3),
     (4, 4), (5, 4), (6, 5), (6, 6)]
hr = [sum(1 << c for u, c in F if u == r) for r in range(7)]
hc = [sum(1 << r for r, v in F if v == c) for c in range(7)]
match = [1, 2, 4, 0, 0, 0, 0]
margin = tuple(3 - m.bit_count() for m in match)
opts = {d: list(itertools.combinations(range(7), d)) for d in set(margin)}

@lru_cache(None)
def completions(i, residual):
    if i == 7:
        return int(not any(residual))
    total = 0
    for ss in opts[margin[i]]:
        a = list(residual)
        if all(a[j] for j in ss):
            for j in ss:
                a[j] -= 1
            if max(a) <= 6 - i:
                total += completions(i + 1, tuple(a))
    return total

def block(residual):
    result = []
    for i in range(7):
        z = rng.randrange(completions(i, residual))
        for ss in opts[margin[i]]:
            a = list(residual)
            if not all(a[j] for j in ss):
                continue
            for j in ss:
                a[j] -= 1
            w = completions(i + 1, tuple(a)) if max(a) <= 6 - i else 0
            if z < w:
                result.append(sum(1 << j for j in ss))
                residual = tuple(a)
                break
            z -= w
    return result

def subset_unions(rows):
    a = [0] * 128
    for i, row in enumerate(rows):
        for j in range(1 << i):
            a[(1 << i) | j] = a[j] | row
    return np.array(a, dtype=np.uint8)

perms = np.array(list(itertools.permutations(range(7))), dtype=np.uint8)
pm = (1 << perms).astype(np.uint8)
images = np.empty((len(perms), 128), dtype=np.uint8)
images[:, 0] = 0
for i in range(7):
    images[:, 1 << i:2 << i] = images[:, :1 << i] | pm[:, i:i+1]
pc = np.array([i.bit_count() for i in range(128)], dtype=np.int16)
L = np.tile(np.arange(128), 128)
H = np.repeat(np.arange(128), 128)
sz = pc[L] + pc[H]
elig = (sz >= 1) & (sz <= 11)
wantA = tuple(4 - m.bit_count() for m in hc)
wantB = tuple(4 - m.bit_count() for m in hr)

hist = Counter()
basebest = Counter()
paircount = tested = 0
bestscore = -1
best = None

for trial in range(512):
    A = block(wantA)  # low rows to high columns
    Bt = block(wantB)  # low columns to high rows
    B = [sum(1 << i for i in range(7) if Bt[i] >> r & 1) for r in range(7)]
    ia = np.flatnonzero(~(pm & np.array(A, dtype=np.uint8)).any(axis=1))
    ib = np.flatnonzero(~(pm & np.array(B, dtype=np.uint8)).any(axis=1))
    ai, bi = images[ia], images[ib]
    paircount += len(ia) * len(ib)
    tested += 1
    if not len(ia) or not len(ib):
        basebest[-1] += 1
        continue

    nl = subset_unions(match)[L] | subset_unions(B)[H]
    nh = subset_unions(A)[L] | subset_unions(hr)[H]
    # Lower bound only on the FINAL expansion, minimized over possible images.
    dl = np.maximum(0, pc[nl] - pc[H])
    dh = np.maximum(0, pc[nh] - pc[L])
    lower = dl + dh
    strong = np.ones((len(ia), len(ib)), dtype=bool)

    def external(x):
        a = pc[nh[x] & ~ai[:, L[x]]]
        b = pc[nl[x] & ~bi[:, H[x]]]
        return a[:, None] + b

    for x in np.flatnonzero(elig & (lower < 3)):
        strong &= external(x) >= 3

    score = np.zeros_like(strong, dtype=np.int8)
    for r, c in F:
        low_inc = sum(1 << i for i in range(7) if A[i] >> c & 1)
        # This specific column must contribute at least one external neighbor.
        possible = (elig & (dl + np.maximum(1, dh) <= 3)
                    & ((L & low_inc) == 0) & ((H & hc[c]) == (1 << r)))
        witnessed = np.zeros_like(strong)
        for x in np.flatnonzero(possible):
            outside = (ai[:, L[x]] & (1 << c)) == 0
            if outside.any():
                witnessed |= outside[:, None] & (external(x) == 3)
        score += witnessed

    counts = np.bincount(score[strong], minlength=11)
    hist.update({i: int(n) for i, n in enumerate(counts) if n})
    maximum = max((i for i, n in enumerate(counts) if n), default=-1)
    basebest[maximum] += 1
    if maximum > bestscore:
        j, k = np.argwhere(strong & (score == maximum))[0]
        p = [7 + int(v) for v in perms[ia[j]]] + [int(v) for v in perms[ib[k]]]
        matrix = [match[i] | (A[i] << 7) for i in range(7)]
        matrix += [B[i] | (hr[i] << 7) for i in range(7)]
        bestscore, best = maximum, (trial, matrix, p)
    if maximum == 10 or time.monotonic() - start > 205:
        break

print("labeled completions per independent block:", completions(0, wantA), completions(0, wantB))
print("sampled matrices:", tested, "all legal pairings:", paircount)
print("strong pairings by number of simultaneously critical heavy entries:", sorted(hist.items()))
print("sampled matrices by best strong pairing (-1 = none):", sorted(basebest.items()))

if best is not None:
    trial, matrix, p = best
    inv = [p.index(c) for c in range(14)]
    D = [sum(1 << inv[c] for c in range(14) if m >> c & 1) for m in matrix]
    heavy = [(7+r, inv[7+c]) for r, c in F]
    full = (1 << 14) - 1
    def reach(rows, u, allowed):
        seen = 1 << u
        todo = seen
        while todo:
            b = todo & -todo
            todo ^= b
            new = rows[b.bit_length()-1] & allowed & ~seen
            todo |= new
            seen |= new
        return seen
    def trans(rows):
        return [sum(1 << u for u, m in enumerate(rows) if m >> v & 1) for v in range(14)]
    rev = trans(D)
    cuts = [sum(1 << i for i in s) for k in range(3)
            for s in itertools.combinations(range(14), k)]
    for s in cuts:
        allowed = full ^ s
        u = (allowed & -allowed).bit_length() - 1
        assert reach(D, u, allowed) == reach(rev, u, allowed) == allowed

    cert = {}
    for u, m in enumerate(D):
        for v in range(14):
            if not (m >> v & 1):
                continue
            de = D.copy()
            de[u] ^= 1 << v
            for s in cuts:
                if s & ((1 << u) | (1 << v)):
                    continue
                shore = reach(de, u, full ^ s)
                if not (shore >> v & 1):
                    cert[u, v] = (s, shore)
                    break
    assert len(cert) == 39 + bestscore
    assert set(zip(map(int.bit_count, D), map(int.bit_count, rev))) == {(3, 4), (4, 3)}
    print("best trial (zero-based), unpaired row masks, row-to-column p:", trial, matrix, p)
    print("paired adjacency row masks:", D)
    print("direct deletion checks:", len(cuts), "critical arcs:", len(cert), "/ 49")
    print("heavy (tail,head): (separator mask, tail shore mask), or None if removable:",
          [(e, cert.get(e)) for e in heavy])
```
