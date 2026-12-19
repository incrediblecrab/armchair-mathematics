```python
import os
import tempfile
import time
from collections import Counter
from functools import cache

import numpy as np

start = time.monotonic()
work = tempfile.mkdtemp(prefix="kalai15-")
n = 15
A = 9598
chords = [(i, j) for i in range(n) for j in range(i + 2, n)
          if (i, j) != (0, n - 1)]
bit = {e: 1 << k for k, e in enumerate(chords)}
rotbit = [bit[tuple(sorted(((i + 1) % n, (j + 1) % n)))] for i, j in chords]
lut = [[sum(rotbit[8*h+k] for k in range(min(8, len(chords)-8*h))
            if x >> k & 1) for x in range(256)] for h in range(12)]

def rotate(x):
    return sum(t[b] for t, b in zip(lut, x.to_bytes(12, "little")))

@cache
def triang(i, j):
    if j <= i + 1:
        return [0]
    out = []
    for k in range(i + 1, j):
        e = bit.get((i, k), 0) | bit.get((k, j), 0)
        right = triang(k, j)
        for x in triang(i, k):
            z = x | e
            out.extend(z | y for y in right)
    return out

pending = set(triang(0, 14))
triang.cache_clear()
assert len(pending) == 742900
orbits = []
while pending:
    x = pending.pop()
    r = [x]
    y = rotate(x)
    while y != x:
        pending.remove(y)
        r.append(y)
        y = rotate(y)
    h = r.index(min(r))
    orbits.append(r[h:] + r[:h])
orbits.sort(key=lambda r: r[0])
N = len(orbits)
assert N == 49536 and orbits[A][0] == 0x200000000800000fbb

lo = np.empty((N, 15), dtype=np.uint64)
hi = np.empty_like(lo)
q = np.empty(N, dtype=np.int16)
signatures = []
for i, r in enumerate(orbits):
    l = len(r)
    assert l in (5, 15) and r[0].bit_count() == 12
    q[i] = sum(bool(x & 1) for x in r)  # fixed ear (0,2)
    signatures.append((l, sum(1 << j for j in range(1, l) if r[0] & r[j])))
    rr = r * (15 // l)
    lo[i] = [x & ((1 << 64) - 1) for x in rr]
    hi[i] = [x >> 64 for x in rr]
assert int(q.sum()) == 208012 and q[A] == 4
del orbits, pending

def rol(x, j, l=15):
    return ((x << j) | (x >> (l-j))) & ((1 << l)-1)

def positions(x):
    while x:
        v = x & -x
        yield v.bit_length()-1
        x ^= v

types = sorted(set(signatures))
type_id = {s: i for i, s in enumerate(types)}
typ = np.array([type_id[s] for s in signatures], dtype=np.int16)
del signatures
words = np.arange(32768, dtype=np.uint32)
pop = np.array([i.bit_count() for i in range(32768)], dtype=np.uint8)
canon = {l: np.minimum.reduce([rol(words[:1 << l], j, l) for j in range(l)])
         for l in (5, 15)}
patterns, inv = np.unique(canon[15], return_inverse=True)
inv = inv.astype(np.uint16)
nt = len(types)
dp = np.zeros((nt, 32768), dtype=np.uint8)
neighbors = np.zeros((nt, 15), dtype=np.uint16)
templates = []
for t, (l, p) in enumerate(types):
    for j in range(l):
        h = 1 << j
        row = rol(p, j, l)
        neighbors[t, j] = row
        dp[t, h:2*h] = np.maximum(dp[t, :h], 1 + dp[t, words[:h] & row])
    end = 1 << l
    templates.append([int(k) for k in np.flatnonzero(
        (canon[l] == words[:end]) & (dp[t, :end] == pop[:end]))])
    if end < 32768:
        dp[t] = np.tile(dp[t, :end], 32768 // end)

# A pair graph is determined by the two internal graphs and the 15-bit
# cross-neighborhood of rotation zero, up to cyclic shift of that neighborhood.
pair = np.empty((nt, nt, len(patterns)), dtype=np.uint8)
shifted = [rol(patterns, j) for j in range(15)]
for t, ks in enumerate(templates):
    common = np.full((len(ks), len(patterns)), 32767, dtype=np.uint16)
    for h, k in enumerate(ks):
        for j in positions(k):
            common[h] &= shifted[j].astype(np.uint16)
    sizes = pop[ks, None]
    for u in range(nt):
        pair[t, u] = (sizes + dp[u, common]).max(axis=0)

def cross(i, js):
    hits = ((lo[js] & lo[i, 0]) | (hi[js] & hi[i, 0])) != 0
    return np.packbits(hits, axis=-1, bitorder="little").view("<u2").reshape(-1)

def pairrow(i, js):
    return pair[typ[i], typ[js], inv[cross(i, js)]].astype(np.int16)

allids = np.arange(N)
aw = cross(A, slice(None))
ex = pair[typ[A], typ, inv[aw]].astype(np.int16) - q[A] - q
hist = Counter(map(int, ex[allids != A]))
assert [hist[i] for i in range(1, 8)] == [2853,12257,17196,11170,4925,1112,22]
defect = dp[typ, -1].astype(np.int16) - q
ak = sorted((k for k in templates[typ[A]] if k.bit_count() > q[A]),
            key=lambda k: (-k.bit_count(), k))
assert Counter(k.bit_count() for k in ak) == {5: 26, 6: 10, 7: 1}
print("orbits, types, defect histogram:", N, nt, sorted(Counter(map(int, defect)).items()))
print("A pair excess histogram:", sorted(hist.items()), flush=True)

def cap(p, k):
    s = 32767
    for j in positions(k):
        s &= rol(p, j)
    return s

def mix(b, c, pb, pc, bc):
    tb, tc = int(typ[b]), int(typ[c])
    lb, lc = types[tb][0], types[tc][0]
    pb &= (1 << lb)-1
    pc &= (1 << lc)-1
    db, dc = dp[tb], dp[tc]
    rows = [rol(bc, j) for j in range(lb)]
    inner = neighbors[tb].tolist()
    best = 0

    def visit(x, y, h):
        nonlocal best
        wy = int(dc[y])
        best = max(best, h + wy, h + int(db[x]))
        while x and h + int(db[x]) + wy > best:
            v = x & -x
            j = v.bit_length()-1
            x ^= v
            visit(x & inner[j], y & rows[j], h+1)
    visit(pb, pc, 0)
    return best

def absorption(a, b, c, ab, ac, bc, ks):
    goal = int(q[a] + q[b] + q[c])
    assert int(pair[typ[b], typ[c], inv[bc]]) == int(q[b]+q[c])
    profile = []
    for k in ks:
        m = mix(b, c, cap(ab, k), cap(ac, k), bc)
        if k.bit_count() + m > goal:
            return None
        profile.append(m)
    return profile

path = os.path.join(work, "tables.npz")
np.savez(path, lo=lo, hi=hi, q=q, types=np.array(types), typ=typ, dp=dp,
         neighbors=neighbors, inv=inv, pair=pair, defect=defect, ex=ex)
print("table artifact:", path, flush=True)

order0 = sorted((i for i in range(N) if i != A),
                key=lambda i: (int(ex[i]), -int(q[i]), i))
triple = None
attempts = 0
for defects_only in (True, False):
    pool = np.array([i for i in order0 if not defects_only or defect[i] > 0])
    for b0 in pool[:48]:
        b = int(b0)
        bw = cross(b, pool)
        ok = ((pool != b) & (ex[b] <= q[pool]) & (ex[pool] <= q[b]) &
              (pair[typ[b], typ[pool], inv[bw]] == q[b] + q[pool]))
        for z in np.flatnonzero(ok)[:128]:
            c = int(pool[z])
            attempts += 1
            prof = absorption(A, b, c, int(aw[b]), int(aw[c]), int(bw[z]), ak)
            if prof is not None:
                triple = (A, b, c)
                print("passing triple, q, defects, omega:", triple, q[list(triple)].tolist(),
                      defect[list(triple)].tolist(), int(q[list(triple)].sum()))
                print("representatives:", [hex((int(hi[i,0]) << 64) | int(lo[i,0])) for i in triple])
                print("K mask : restricted omega:", list(zip(ak, prof)), flush=True)
                break
        if triple is not None:
            break
    if triple is not None:
        break
print("eligible tight pairs tested for absorption:", attempts, flush=True)

if triple is not None:
    score = np.zeros(N, dtype=np.int16)
    for k in range(64):
        j = (137 + 1217*k) % N
        score += (allids != j) & (pairrow(j, slice(None)) == q[j] + q)
    order = np.lexsort((allids, q, -defect, score, defect == 0))
    free = np.ones(N, dtype=bool)  # indexed by position in order
    free[np.isin(order, triple)] = False
    qo, do = q[order], defect[order]
    pairs, failed = [], []
    cursor = 0
    for pos, raw_i in enumerate(order):
        if do[pos] == 0 or time.monotonic()-start > 235:
            break
        cursor = pos+1
        if not free[pos]:
            continue
        i = int(raw_i)
        free[pos] = False
        candidates = np.flatnonzero(free & (qo >= defect[i]) & (do <= q[i]))
        partner = None
        left = 0
        for right in (32, 256, 2048, len(candidates)):
            if left >= len(candidates):
                break
            right = min(right, len(candidates))
            if right <= left:
                continue
            slots = candidates[left:right]
            js = order[slots]
            good = np.flatnonzero(pairrow(i, js) == q[i] + q[js])
            if len(good):
                partner = int(slots[good[0]])
                break
            left = right
        if partner is None:
            failed.append(i)
        else:
            free[partner] = False
            pairs.append((i, int(order[partner])))
    unfinished = order[free & (do > 0)]
    singles = order[free & (do == 0)]
    assert 3 + 2*len(pairs) + len(failed) + len(singles) + len(unfinished) == N
    state = os.path.join(work, "matching.npz")
    np.savez(state, triple=triple, pairs=np.array(pairs, dtype=np.int32).reshape(-1, 2),
             failed=np.array(failed, dtype=np.int32), singles=singles,
             unfinished=unfinished, order=order, free=free, cursor=cursor)
    print("pairs, tight singletons, failed marks, unprocessed marks:",
          len(pairs), len(singles), len(failed), len(unfinished))
    print("first failed marks:", failed[:40])
    print("matching artifact:", state, flush=True)
print("elapsed seconds:", round(time.monotonic()-start, 2))
```
