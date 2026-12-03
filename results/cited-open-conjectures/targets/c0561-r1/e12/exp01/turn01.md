```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import base64, hashlib, itertools, math, random, struct, time, zlib
import numpy as np
from scipy.optimize import linprog

start = time.monotonic()
p, q = 0x357, 0x77b
N, FULL = 65536, 65535
X = np.arange(N, dtype=np.int32)
rank = np.fromiter((i.bit_count() for i in range(N)), np.uint8, N)

def image(a, perm):
    return sum(1 << perm[i] for i in range(16) if a >> i & 1)

translations = [[i ^ t for i in range(16)] for t in range(16)]
def orbit(a):
    return sorted({image(a, perm) for perm in translations})

P, Q = orbit(p), orbit(q)
assert not any(a & b == a for a in P for b in Q)
host = rank == 8
for a in P:
    host &= (X & a) != a
for b in Q:
    host &= (X & b) != X
host[P + Q] = True
print("pins", hex(p), hex(q), "host rank sizes",
      [(j, int(host[rank == j].sum())) for j in (7, 8, 9)], flush=True)

oid = np.full(N, -1, dtype=np.int32)
orbs = []
for a in np.flatnonzero(rank == 7):
    a = int(a)
    if oid[a] < 0:
        o = orbit(a)
        oid[o] = len(orbs)
        orbs.append(o)
O = np.array(orbs, dtype=np.int32)
assert O.shape == (715, 16)

# Average each order inequality over linear relabelings preserving the host,
# including relabelings preserving it after complementation. Complementation
# preserves shattering and has no effect after all coordinates are downshifted.
parent = list(range(len(O)))
def root(i):
    while parent[i] != i:
        parent[i] = parent[parent[i]]
        i = parent[i]
    return i

stab = 0
P, Q = set(P), set(Q)
for basis in itertools.permutations(range(1, 16), 4):
    perm = [0]
    for v in basis:
        if v in perm:
            break
        perm += [a ^ v for a in perm]
    else:
        a, b = image(p, perm), image(q, perm)
        if not ((a in P and b in Q) or ((FULL ^ a) in Q and (FULL ^ b) in P)):
            continue
        stab += 1
        for i, s in enumerate(O[:, 0]):
            u, v = root(i), root(int(oid[image(int(s), perm)]))
            parent[u] = v

_, classes = np.unique([root(i) for i in range(len(O))], return_inverse=True)
width = np.bincount(classes).astype(np.int64)
ind = np.argsort(classes, kind="stable")
offsets = np.r_[0, np.cumsum(width)[:-1]]
grouped = O[ind].ravel()
print("host stabilizer", stab, "seven-orbit classes", len(width), flush=True)

def pack(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")

E = pack(host)
low = pack(rank <= 6)
lo = [pack((X & (1 << i)) == 0) for i in range(16)]
def row(order):
    f = E
    for i in order:
        d = 1 << i
        move = ((f >> d) & lo[i]) & ~f
        f ^= move | (move << d)
    l = (f & low).bit_count()
    bits = np.unpackbits(np.frombuffer(f.to_bytes(8192, "little"), np.uint8),
                         bitorder="little")
    c = np.add.reduceat(bits[grouped].reshape(-1, 16).sum(axis=1, dtype=np.int64),
                        offsets)
    return l, c

rng = random.Random(1707001)
rows, ls = [], []
def generate(n):
    while len(ls) < n:
        order = list(range(16))
        if ls:
            rng.shuffle(order)
        l, c = row(order)
        ls.append(l)
        rows.append(c)

def certificate(w, C, L):
    w = np.asarray(w, dtype=np.int64)
    den = int(w.sum())
    if not den:
        return None
    num = int(10 * (w @ (L - 8008)) +
              np.maximum(0, 10 * (w @ C) - 48 * den * width).sum())
    return num, den

for n in (64, 256, 1024, 4096, 8192):
    if time.monotonic() - start > 213:
        break
    generate(n)
    C, L = np.array(rows, dtype=np.int64), np.array(ls, dtype=np.int64)
    single = 10 * (L - 8008) + np.maximum(0, 10*C - 48*width).sum(axis=1)
    print("orders", n, "l range", (int(L.min()), int(L.max())),
          "l+sum(c) range", (int((L+C.sum(1)).min()), int((L+C.sum(1)).max())),
          "best single", int(single.min()), flush=True)
    # y_j is the fraction of true flags in stabilizer class j. Every
    # invariant section satisfies this relaxation, without having to be
    # invariant under the stabilizer. v = |G|-8008.
    A = np.column_stack((np.ones(n), -C))
    res = linprog(np.r_[-10, 48*width], A_ub=A, b_ub=L-8008,
                  bounds=[(None, None)] + [(0, 1)]*len(width),
                  method="highs-ipm", options={"time_limit": 55})
    if not res.success:
        print("LP status", res.message, flush=True)
        continue
    dual = np.maximum(0, -res.ineqlin.marginals)
    w = np.rint(dual * (10**7 / dual.sum())).astype(np.int64)
    num, den = certificate(w, C, L)
    floor = num // den
    # Every member orbit has even size: a singleton orbit would have
    # to be the empty or the full set. Hence Delta is divisible by 4.
    upper = 4*(floor//4)
    print("joint rational bound", f"{num}/{den}", "lattice upper", upper,
          "nonzero order weights", np.count_nonzero(w),
          "relaxation |G|", round(8008+res.x[0], 3),
          "fractional flag classes", int(np.sum((res.x[1:]>1e-7) &
                                                (res.x[1:]<1-1e-7))), flush=True)
    if upper < 5:
        entries = b"".join(struct.pack("<HI", i, int(w[i])) for i in np.flatnonzero(w))
        print("EXCLUDED; seed 1707001, order 0 natural, then random.Random.shuffle;",
              "zlib/base85 little-endian (uint16 order index,uint32 multiplicity):",
              base64.b85encode(zlib.compress(entries, 9)).decode(), flush=True)
        break
print("elapsed", round(time.monotonic()-start, 2))
```
