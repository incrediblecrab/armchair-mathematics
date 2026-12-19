```python
import base64, itertools, random, struct, time, zlib
from collections import Counter
import numpy as np

start = time.monotonic()
F = 65535
X = np.arange(65536, dtype=np.int32)
rank = np.fromiter((i.bit_count() for i in range(65536)), np.uint8)

def orbit(a):
    s = [a]
    for k, m in ((1, 0x5555), (2, 0x3333), (4, 0x0f0f), (8, 0x00ff)):
        s += [((b & m) << k) | ((b >> k) & m) for b in s]
    return sorted(set(s))

oid = np.full(65536, -1, np.int32)
orbs = []
for a in range(65536):
    if oid[a] < 0:
        o = orbit(a)
        oid[o] = len(orbs)
        orbs.append(o)
R = np.array([o[0] for o in orbs], np.int32)
comp = oid[F ^ R]
off = np.flatnonzero(rank[R] != 8)
I7 = np.flatnonzero(rank[R] == 7)
O = np.array([orbs[i] for i in I7], np.int32)
assert O.shape == (715, 16)

perms = []
for basis in itertools.permutations(range(1, 16), 4):
    p = [0]
    for b in basis:
        if b in p:
            break
        p += [a ^ b for a in p]
    else:
        perms.append(p)
assert len(perms) == 20160
gids = np.arange(len(perms))
bits = (1 << np.array(perms, np.int32)).astype(np.uint16)
def lut(b):
    h = np.zeros((len(perms), 256), np.uint16)
    for j in range(8):
        k = 1 << j
        h[:, k:2*k] = h[:, :k] | b[:, j, None]
    return h
A, B = lut(bits[:, :8]), lut(bits[:, 8:])
def act(g, i):
    a = R[i]
    return oid[A[g, a & 255] | B[g, a >> 8]]

pinv = {tuple(p): i for i, p in enumerate(perms)}
inv = np.array([pinv[tuple(np.argsort(p))] for p in perms])
typ = np.full(len(R), -1)
back = typ.copy()
types, canon2 = [], {}
for i in off:
    if typ[i] >= 0:
        continue
    dest = act(gids, i)
    d, at = np.unique(dest, return_index=True)
    typ[d], back[d] = i, inv[at]
    assert np.all(act(back[d], d) == i)
    types.append(i)
    g = gids[dest == i]
    c = np.full(len(R), -1)
    for j in off:
        if c[j] < 0:
            c[act(g, j)] = j
    canon2[i] = c

def canon(i, j):
    def orient(a, b):
        return int(typ[a]), int(canon2[typ[a]][act(back[a], b)])
    return min(orient(i, j), orient(j, i),
               orient(comp[i], comp[j]), orient(comp[j], comp[i]))

pairs = []
for i in types:
    for j in np.flatnonzero(canon2[i] == np.arange(len(R))):
        if i == j or canon(i, j) != (i, j):
            continue
        a = int(R[i])
        if not any((a & b) in (a, b) for b in orbs[j]):
            pairs.append((int(i), int(j)))
ref = canon(oid[0x357], oid[0x77b])
pairs.sort(key=lambda p: (p != ref, p))
assert len(pairs) == 543 and pairs[0] == ref

def pack(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")
lo = [pack((X & (1 << i)) == 0) for i in range(16)]
low = pack(rank <= 6)
rng = random.Random(1707001)
levels = (1, 16, 64, 256, 1024, 4096)
orders = []
for k in range(levels[-1]):
    p = list(range(16))
    if k:
        rng.shuffle(p)
    orders.append(p)

def certify(i, j):
    h = rank == 8
    for u in (i, j):
        if rank[R[u]] < 8:
            for a in orbs[u]:
                h &= (X & a) != a
        else:
            for a in orbs[u]:
                h &= (X & a) != X
    h[orbs[i] + orbs[j]] = True
    sizecap = 10*(int(h.sum()) - 8008)
    if sizecap < 5:
        return 0, 0, sizecap, 1
    e = pack(h)
    a, b = act(gids, i), act(gids, j)
    c, d = comp[i], comp[j]
    g = gids[((a == i) & (b == j)) | ((b == i) & (a == j)) |
             ((a == c) & (b == d)) | ((b == c) & (a == d))]
    labels = I7.copy()
    for chunk in np.array_split(g, (len(g)+63)//64):
        labels = np.minimum(labels, act(chunk[:, None], I7[None, :]).min(0))
    _, cls = np.unique(labels, return_inverse=True)
    width = np.bincount(cls)
    idx = np.argsort(cls, kind="stable")
    offsets = np.r_[0, np.cumsum(width)[:-1]]
    cols = O[idx].ravel()
    D = np.empty(levels[-1], np.int32)
    T = np.empty((levels[-1], len(width)), np.int32)
    done = 0
    best = (sizecap, 1)
    for stage, n in enumerate(levels, 1):
        for s in range(done, n):
            f = e
            for u in orders[s]:
                step = 1 << u
                mv = ((f >> step) & lo[u]) & ~f
                f ^= mv | (mv << step)
            D[s] = 10*((f & low).bit_count() - 8008)
            bv = np.unpackbits(np.frombuffer(f.to_bytes(8192, "little"), np.uint8),
                               bitorder="little")
            cnt = np.add.reduceat(bv[cols].reshape(-1, 16).sum(1, dtype=np.int32),
                                  offsets)
            T[s] = 10*cnt - 48*width
        done = n
        num = int(D[:n].sum() + np.maximum(T[:n].sum(0), 0).sum())
        if num < 5*n:
            return stage, 0, num, n
        if num*best[1] < n*best[0]:
            best = num, n
        if n < 1024:
            continue
        # Exact greedy convex combination. T entries are between -34320
        # and 80080, so summing at most 128 rows fits signed int32.
        Ds, Ts = D[:n], T[:n]
        tmp = np.empty_like(Ts)
        np.maximum(Ts, 0, out=tmp)
        scores = Ds + tmp.sum(1, dtype=np.int64)
        s = int(scores.argmin())
        z, v = int(Ds[s]), Ts[s].copy()
        for k in range(1, 129):
            if k > 1:
                np.add(Ts, v, out=tmp)
                np.maximum(tmp, 0, out=tmp)
                scores = (z + Ds) + tmp.sum(1, dtype=np.int64)
                s = int(scores.argmin())
                z += int(Ds[s])
                v += Ts[s]
            num = int(scores[s])
            assert num == z + int(np.maximum(v, 0).sum())
            if num < 5*k:
                return stage, k, num, k
            if num*best[1] < k*best[0]:
                best = num, k
    return 255, 0, *best

records, hard = [], []
counts = Counter()
for pos, (i, j) in enumerate(pairs):
    if time.monotonic()-start > 240:
        break
    stage, k, num, den = certify(i, j)
    records.append((stage, k, num, den))
    counts[(stage, "greedy" if k else "plain")] += 1
    if stage == 255:
        hard.append((hex(int(R[i])), hex(int(R[j])), num, den))
    if pos == 0:
        print("reference certificate (stage,greedy steps,num,den)", records[-1], flush=True)

print("completed", len(records), "/", len(pairs), "certificate histogram", sorted(counts.items()))
print("not excluded after exact joint search", hard)
print("exclusions by integer upper bound:",
      sorted(Counter(min(4, n//d) if n//d >= 0 else
                     (-1 if n//d >= -10 else -11)
                     for s, k, n, d in records if s != 255).items()),
      "(-11 denotes <=-11; -1 denotes -10 through -1)")
if records:
    certified = [(n/d, pos, n, d) for pos, (s, k, n, d) in enumerate(records) if s != 255]
    if certified:
        _, pos, n, d = max(certified)
        print("largest certified rational bound", n, "/", d,
              tuple(hex(int(R[u])) for u in pairs[pos]))
    # Each record is two bytes: stage (0=size, 1..6=prefix in levels,
    # 255=unresolved), greedy step count (0=equal weights). This regenerates
    # every integer coefficient without an LP solver or floating arithmetic.
    payload = bytes(x for stage, k, _, _ in records for x in (stage, k))
    print("replay table, reference first then canonical masks in numeric order:",
          base64.b85encode(zlib.compress(payload, 9)).decode())
print("elapsed", round(time.monotonic()-start, 2))
```
