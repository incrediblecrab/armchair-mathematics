```python
import itertools, random, time
from collections import Counter
import numpy as np

# Replace the eight greedy certificates by simpler equal-weight certificates
# if possible. Re-enumerate the hosts; do not assume which eight need them.
start = time.monotonic()
X = np.arange(65536, dtype=np.int32)
rank = np.fromiter((i.bit_count() for i in range(65536)), np.uint8)
oid = np.full(65536, -1, np.int32)
orbs = []
for a in range(65536):
    if oid[a] >= 0:
        continue
    o = [a]
    for k, m in ((1, 0x5555), (2, 0x3333), (4, 0x0f0f), (8, 0x00ff)):
        o += [((b & m) << k) | ((b >> k) & m) for b in o]
    o = sorted(set(o))
    oid[o] = len(orbs)
    orbs.append(o)
R = np.array([o[0] for o in orbs], np.int32)
co = oid[65535 ^ R]
I = np.flatnonzero(rank[R] == 7)
O = np.array([orbs[i] for i in I])
off = np.flatnonzero(rank[R] != 8)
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
def canonical(i, j):
    def orient(a, b):
        return int(typ[a]), int(canon2[typ[a]][act(back[a], b)])
    return min(orient(i, j), orient(j, i), orient(co[i], co[j]), orient(co[j], co[i]))

pairs = []
for i in types:
    for j in np.flatnonzero(canon2[i] == np.arange(len(R))):
        if i != j and canonical(i, j) == (i, j):
            a = int(R[i])
            if not any((a & b) in (a, b) for b in orbs[j]):
                pairs.append((int(i), int(j)))
ref = canonical(oid[0x357], oid[0x77b])
pairs.sort(key=lambda t: (t != ref, t))
assert len(pairs) == 543

def pack(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")
low = pack(rank <= 6)
lo = [pack((X & (1 << j)) == 0) for j in range(16)]
steps = [(1 << j, lo[j]) for j in range(16)]
rng = random.Random(1707001)
orders = []
def extend(n):
    while len(orders) < n:
        p = list(range(16))
        if orders:
            rng.shuffle(p)
        orders.append(tuple(steps[j] for j in p))

def setup(i, j):
    h = rank == 8
    for u in (i, j):
        for a in orbs[u]:
            h &= (X & a) != (a if rank[R[u]] < 8 else X)
    h[orbs[i] + orbs[j]] = True
    e = pack(h)
    a, b = act(gids, i), act(gids, j)
    c, d = co[i], co[j]
    g = gids[((a == i) & (b == j)) | ((b == i) & (a == j)) |
             ((a == c) & (b == d)) | ((b == c) & (a == d))]
    labels = I.copy()
    for chunk in np.array_split(g, (len(g)+63)//64):
        labels = np.minimum(labels, act(chunk[:, None], I[None, :]).min(0))
    _, cls = np.unique(labels, return_inverse=True)
    w = np.bincount(cls)
    idx = np.argsort(cls, kind="stable")
    offsets = np.r_[0, np.cumsum(w)[:-1]]
    return e, w, idx, offsets

def screen(pair, levels):
    e, w, idx, offsets = setup(*pair)
    sizecap = 10*(e.bit_count()-8008)
    if sizecap < 5:
        return sizecap, 1, 0
    hits = np.zeros(65536, np.int32)
    lsum, done = 0, 0
    for n in levels:
        extend(n)
        for t in range(done, n):
            f = e
            for k, mask in orders[t]:
                # Sort each two-point fiber independently, occupied first.
                lower, upper = f & mask, (f >> k) & mask
                f = (lower | upper) | ((lower & upper) << k)
            lsum += (f & low).bit_count()
            hits += np.unpackbits(np.frombuffer(f.to_bytes(8192, "little"), np.uint8),
                                  bitorder="little")
        assert int(hits.sum(dtype=np.int64)) == n*e.bit_count()
        v = hits[O].sum(1, dtype=np.int64)
        T = 10*np.add.reduceat(v[idx], offsets) - 48*n*w
        num = 10*(lsum-8008*n) + int(np.maximum(0, T).sum())
        if num < 5*n:
            return num, n, n
        done = n
    return num, n, -1

levels = (1, 16, 64, 256, 1024)
results, remaining = {}, []
for pair in pairs:
    num, den, n = screen(pair, levels)
    if n < 0:
        remaining.append(pair)
    else:
        results[pair] = (num, den, n)
assert len(remaining) == 8
print("eight needing more than 1024 equal-weight orders",
      [(hex(int(R[i])), hex(int(R[j]))) for i, j in remaining], flush=True)

for pair in remaining:
    if time.monotonic()-start > 215:
        break
    num, den, n = screen(pair, (2048, 4096, 8192, 16384, 32768, 65536))
    print("equal-weight refinement", tuple(hex(int(R[u])) for u in pair),
          "bound", num, "/", den, "certified", n >= 0, flush=True)
    if n >= 0:
        results[pair] = num, den, n

from fractions import Fraction
print("certified", len(results), "histogram", sorted(Counter(v[2] for v in results.values()).items()))
worst = max(results, key=lambda p: Fraction(*results[p][:2]))
print("largest equal-weight bound", results[worst][:2], tuple(hex(int(R[u])) for u in worst))
print("elapsed", round(time.monotonic()-start, 2))
```
