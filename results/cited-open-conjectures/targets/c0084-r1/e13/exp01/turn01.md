```python
from collections import Counter
from functools import cache
from itertools import combinations
import numpy as np

E = (1, 2, 3, 4, 5, 6)
seed = (3, 2, 1, 6, 5, 4)
pairs = list(combinations(range(6), 2))

def length(v):
    return sum(abs((v[j] - v[i]) // 6) for i, j in pairs)

def maximal(v):
    return v[0] > v[1] > v[2] and v[3] > v[4] > v[5]

def lift(v):
    return tuple(sorted(v[:3], reverse=True) + sorted(v[3:], reverse=True))

def left(v, a):
    return tuple(h + (h % 6 == a) - (h % 6 == (a+1) % 6) for h in v)

def swap(v, t):
    i, j, k = t
    u = list(v)
    u[i], u[j] = v[j] + 6*k, v[i] - 6*k
    return tuple(u)

r, s = (1, 4, 0), (1, 4, -1)
assert swap(seed, r) == (3, 5, 1, 6, 2, 4)
assert swap(seed, s) == (3, -1, 1, 6, 8, 4)

# Left weak order reaches every minimal representative, hence every maximal lift.
W, seen, level = [], {seed}, {seed}
for h in range(21):
    assert all(length(v) == h+6 for v in level)
    W.extend(sorted(level))
    if h < 20:
        level = {u for v in level for a in range(6)
                 if maximal(u := left(v, a)) and u not in seen}
        seen.update(level)
idx = {v: i for i, v in enumerate(W)}
N = len(W)
L = np.array([length(v) for v in W], dtype=np.int16)
A = np.array(W, dtype=np.int16)
full = (1 << N) - 1
nb = (N + 7) // 8

def pack(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

def unpack(b):
    return np.unpackbits(np.frombuffer(b.to_bytes(nb, "little"), dtype=np.uint8),
                         bitorder="little", count=N)

# For maximal tops only p=3,6 are needed: within either descending block
# the intermediate rank is min(rank_at_start + prefix_size, rank_at_end).
# Periodicity handles the other blocks. Below the q range the unclipped
# sums agree (fixed window sum and distinct residues); above it all are 0.
cols, cuts = [], []
for p in (3, 6):
    C = A.copy()
    C[:, p:] -= 6
    for q in range(int(C.min()), int(C.max()) + 2):
        col = np.maximum(0, (C-q)//6 + 1).sum(axis=1)
        lo, hi = int(col.min()), int(col.max())
        if lo != hi:
            cols.append(col.astype(np.uint8))
            cuts.append([None if h <= lo else pack(col >= h) for h in range(hi+1)])
ranks = np.column_stack(cols)

@cache
def upper_id(i):
    out = full
    for tab, val in zip(cuts, ranks[i].tolist()):
        b = tab[val]
        if b is not None:
            out &= b
    return out

def upper(v):
    # Right W_J-stability holds for every top here; this is only an
    # interval-membership shortcut, not a maximal-neighbor test.
    i = idx.get(lift(v))
    return 0 if i is None else upper_id(i)

starts = [v for i, v in enumerate(W) if L[i] <= 13 and v[1] < v[4] < v[1]+6
          and not maximal(swap(v, r)) and not maximal(swap(v, s))]
surv, union = {}, 0
for x in starts:
    xr, xs = swap(x, r), swap(x, s)
    xrs, xsr = swap(xr, s), swap(xs, r)
    b = upper(xrs) & upper(xsr) & ~upper(swap(xrs, r)) & ~upper(swap(xsr, s))
    if b:
        assert b & ~(upper(x) & upper(xr) & upper(xs)) == 0
        surv[x] = np.flatnonzero(unpack(b))
        union |= b
first48 = np.flatnonzero(unpack(union))[:48]
print("maximal tops enumerated, starts before/after slice, distinct surviving tops, pairs:",
      N, len(starts), len(surv), union.bit_count(), sum(map(len, surv.values())), flush=True)

# Every simple left step moves each value by at most 1, so a reflection
# of length <=52 has |j+6k-i|<=52. The k loop therefore contains them all.
T = []
for i, j in pairs:
    for k in range(-10, 11):
        t = (i, j, k)
        h = length(swap(E, t))
        if h <= 52:
            T.append((t, h))
gate = {h: pack(2*L >= h) for _, h in T}

@cache
def degree(v):
    d = np.zeros(N, dtype=np.int16)
    for t, h in T:
        b = upper(swap(v, t)) & gate[h]
        if b:
            d += unpack(b)
    return d

def upward(v):
    for t, h in T:
        y = swap(v, t)
        j = idx.get(y)  # actual window, not lift(y)
        if j is not None and L[j] > length(v):
            yield t, h, y, j

scopes = ("first 48 distinct tops", "first 48 tops per start", "all survivors")
stats = {name: (Counter(), Counter()) for name in scopes}
neutral_by_start = {}
best = None
for x, ids in surv.items():
    qx = degree(x)[ids] - L[ids]
    assert np.all(qx >= 0)
    neutral = qx == 0
    nd = np.zeros(len(ids), dtype=np.int16)
    if np.any(neutral):
        ni = ids[neutral]
        for z in (swap(x, r), swap(x, s)):
            assert np.all(degree(z)[ni] > L[ni])
        for t, h, y, j in upward(x):
            active = neutral & unpack(upper_id(j) & gate[h])[ids].astype(bool)
            if np.any(active):
                ii = ids[active]
                nd[active] += degree(y)[ii] > L[ii]
        neutral_by_start[x] = dict(sorted(Counter(nd[neutral].tolist()).items()))
    masks = (np.isin(ids, first48), np.arange(len(ids)) < 48, np.ones(len(ids), bool))
    for name, mask in zip(scopes, masks):
        stats[name][0].update(qx[mask].tolist())
        stats[name][1].update(nd[mask & neutral].tolist())
    if x == seed:
        print("seed surviving tops and full defect histogram:", len(ids),
              dict(sorted(Counter(qx.tolist()).items())))
    k = int(np.lexsort((ids, nd, qx))[0])
    key = (int(qx[k]), int(nd[k]), int(ids[k]), length(x), x)
    if best is None or key < best:
        best = key

for name, (qh, dh) in stats.items():
    print(name, "pairs:", sum(qh.values()), "q_x histogram:", dict(sorted(qh.items())),
          "positive maximal detector count histogram for neutral pairs:", dict(sorted(dh.items())))
print("neutral starts:", len(neutral_by_start))
if len(neutral_by_start) <= 48:
    print("detector counts per neutral start:", neutral_by_start)

if best is not None:
    q, n, j, _, x = best
    w, xr, xs = W[j], swap(x, r), swap(x, s)
    print("least (start defect, detector count if neutral, top length, top window):")
    print("x, w, xr, xs:", x, w, xr, xs)
    print("lengths:", [length(v) for v in (x, w, xr, xs)],
          "degrees at x,xr,xs:", [int(degree(v)[j]) for v in (x, xr, xs)])
    print("slice tests rs,sr,rsr,srs:", [
        (upper(v) >> j) & 1 for v in
        (swap(xr,s), swap(xs,r), swap(swap(xr,s),r), swap(swap(xs,r),s))])
    edges = [(t, y, length(y), int(degree(y)[j])) for t, h, y, i in upward(x)
             if (upper_id(i) & gate[h]) >> j & 1]
    print("all upward maximal neighbors (0-based i,j,k; window; length; degree):", edges)
    print("counterexample:", q == 0 and n == 0)
```
