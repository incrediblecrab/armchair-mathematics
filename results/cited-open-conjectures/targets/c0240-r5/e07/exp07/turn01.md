```python
from itertools import combinations, islice
from math import comb
from functools import lru_cache
import numpy as np

N, STAR = 37, 1 << 32
A = list(range(5, 18))
level = np.array([m.bit_count() for m in range(256)])
trip = np.flatnonzero(level == 3)
four = np.flatnonzero((level == 4) & (np.arange(256) < 128))
ijk = list(combinations(range(8), 3))
shifts = {}
moment = np.zeros((37 * 37, len(A)), dtype=np.int16)
for j, a in enumerate(A):
    b = (0, 1, 2, a, a + 1)
    v = [sum(1 << ((t + x) % N) for x in b) for t in range(N)]
    shifts[a] = np.array(v, dtype=np.uint64)
    for x, y in combinations(range(1, N), 2):
        u = (v[0] | v[x] | v[y]).bit_count()
        moment[37*x + y, j] = 1 << (15 - u)

bytepc = np.array([x.bit_count() for x in range(256)], dtype=np.uint8)
def weights(a, W):
    W = np.asarray(W)
    m = len(W)
    u = np.zeros((256, m), dtype=np.uint64)
    for i in range(8):
        k = 1 << i
        u[k:2*k] = u[:k] | shifts[a][W[:, i]]
    if hasattr(np, "bitwise_count"):
        p = np.bitwise_count(u)
    else:
        p = bytepc[u.view(np.uint8).reshape(256, m, 8)].sum(2)
    h = np.left_shift(np.int64(1), 37 - p.astype(np.int64))
    for i in range(8):
        z = h.reshape(-1, 2, 1 << i, m)
        z[:, 0] -= z[:, 1]
    assert h.min() >= 0 and np.all(h.sum(0) == 1 << 37)
    return h

def relaxed(h):
    # Drop triple-triple and triple-four conflicts, but retain complement conflicts.
    return (h[level >= 5].sum(0) + np.maximum(h[four], h[255-four]).sum(0)
            + np.maximum(0, h[trip] - h[255-trip]).sum(0))

def optimize(a, W):
    h = list(map(int, weights(a, [W])[:, 0]))
    hi = [int(f if h[f] >= h[255-f] else 255-f) for f in four]
    loss = [h[f] - h[255-f] for f in hi]
    base = sum(h[m] for m in range(256) if m.bit_count() >= 5) + sum(h[f] for f in hi)
    # A nonpositive-gain triple can be discarded: it can only restrict the fours.
    t = sorted((int(x) for x in trip if h[x] > h[255-x]),
               key=lambda x: h[x] - h[255-x], reverse=True)
    d = [h[x] - h[255-x] for x in t]
    bad = [sum(1 << j for j, y in enumerate(t) if not x & y) for x in t]
    force = [sum(1 << j for j, f in enumerate(hi) if not x & f) for x in t]

    @lru_cache(maxsize=16384)
    def cost(mask):
        s = 0
        while mask:
            q = mask & -mask
            s += loss[q.bit_length()-1]
            mask ^= q
        return s

    best, choice = base, 0
    def branch(free, paid, val, used):
        nonlocal best, choice
        if val > best:
            best, choice = val, used
        if not free:
            return
        # Partition remaining triples into disjoint pairs and singletons.
        # At most the heavier gain in each pair can be collected.
        g, ub = free, val
        while g:
            q = g & -g
            i = q.bit_length()-1
            g ^= q
            partners = g & bad[i]
            g ^= partners & -partners
            ub += d[i]
        if ub <= best:
            return
        q = free & -free
        i = q.bit_length()-1
        g = free ^ q
        branch(g & ~bad[i], paid | force[i],
               val + d[i] - cost(force[i] & ~paid), used | q)
        branch(g, paid, val, used)
    branch((1 << len(t))-1, 0, base, 0)
    T = [x for i, x in enumerate(t) if choice >> i & 1]
    F4 = [f if all(f & x for x in T) else 255-f for f in hi]
    acc = T + F4 + [m for m in range(256) if m.bit_count() >= 5 and 255-m not in T]
    assert all(x & y for x in acc for y in acc)
    assert best == sum(h[x] for x in acc)
    return best, T, F4

# Enumerate each translation orbit exactly once. Start immediately after a
# largest gap, and break ties by the lexicographically largest cyclic gap word.
def necklaces():
    it = combinations(range(1, 33), 7)
    while True:
        p = np.fromiter(islice(it, 16384), dtype=np.dtype((np.int16, 7)))
        if not len(p):
            return
        w = np.column_stack((np.zeros(len(p), dtype=np.int16), p))
        gaps = np.empty_like(w)
        gaps[:, 0] = 37 - w[:, -1]
        gaps[:, 1:] = np.diff(w, axis=1)
        keep = gaps[:, 0] >= gaps[:, 1:].max(1)
        w, gaps = w[keep], gaps[keep]
        if not len(w):
            continue
        code = np.zeros(len(w), dtype=np.int64)
        for col in gaps.T:
            code = (code << 6) | col
        keep = np.ones(len(w), dtype=bool)
        rot = code.copy()
        for _ in range(7):
            rot = ((rot << 6) & ((1 << 48)-1)) | (rot >> 42)
            keep &= code >= rot
        if keep.any():
            yield w[keep]

# Each accepted member realizes some triple. Thus the sum of all 56 triple
# containment counts is a rigorous first upper bound, in units of 2^22.
cut = 768  # 3/4 star in those units
nc = 0
reached = [0]*len(A)
topmoment = [0]*len(A)
toprel = [(-1, None) for _ in A]
pending = []
for w in necklaces():
    nc += len(w)
    M = np.zeros((len(w), len(A)), dtype=np.int16)
    for i, j, k in ijk:
        M += moment[37*(w[:, j]-w[:, i]) + w[:, k]-w[:, i]]
    for j, a in enumerate(A):
        topmoment[j] = max(topmoment[j], int(M[:, j].max()))
        ix = np.flatnonzero(M[:, j] >= cut)
        reached[j] += len(ix)
        for off in range(0, len(ix), 512):
            ww = w[ix[off:off+512]]
            h = weights(a, ww)
            ub = np.minimum(relaxed(h), h[level >= 3].sum(0))
            b = int(ub.argmax())
            if ub[b] > toprel[j][0]:
                toprel[j] = int(ub[b]), tuple(map(int, ww[b]))
            pending.extend((a, tuple(map(int, ww[z]))) for z in np.flatnonzero(ub > STAR))
assert nc == comb(36, 7)//8
print("translation orbits per a:", nc, "star:", STAR, "sieve threshold:", cut << 22)
print("a, max triple moment / 2^22, marks reaching sieve threshold, max upper bound among these, example")
for j, a in enumerate(A):
    print(a, topmoment[j], reached[j], *toprel[j])
print("marks still permitting strict excess:", len(pending), flush=True)

tested = set(pending)
tested.update((a, W) for a, (_, W) in zip(A, toprel) if W is not None)
tested.update((a, tuple(range(8))) for a in A)
record = (-1, None)
for a, W in sorted(tested):
    value, T, F4 = optimize(a, W)
    if value > record[0]:
        record = value, (a, W, T, F4)
    if value > STAR:
        print("COUNTEREXAMPLE (bit i indexes sorted W):", value, a, W, T, F4, flush=True)
        break
else:
    print("No strict excess. Exactly optimized", len(tested), "marks;",
          "largest verified accepted sum and certificate:", record)
```
