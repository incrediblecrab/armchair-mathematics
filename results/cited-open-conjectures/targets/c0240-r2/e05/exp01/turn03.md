```python
import base64
import hashlib
import math
import random
import struct
import time
import zlib
import numpy as np

start = time.monotonic()
n = 31
ALL = (1 << n) - 1
U = np.uint32

# Rebuild the screen in this run; no cross-run filesystem dependency.
def tables(points):
    s = np.zeros(1, dtype=np.int16)
    m = np.zeros(1, dtype=U)
    for x in points:
        s = np.concatenate((s, (s + x) % n))
        m = np.concatenate((m, m | U(1 << x)))
    return s, m

p = [pow(3, j, n) for j in range(30)]
assert len(set(p)) == 30
ls, lm = tables(p[:15])
hs, hm = tables(p[15:])
pc = np.array([i.bit_count() for i in range(65536)], dtype=np.uint8)

def pop(x):
    return pc[x & U(65535)] + pc[x >> U(16)]

def rot(x, s, w):
    return ((x << U(s)) & U((1 << w) - 1)) | (x >> U(w - s))

parts = []
for r in range(n):
    lo = np.flatnonzero(ls == r).astype(U)
    hi = np.flatnonzero(hs == (-r) % n).astype(U)
    x = ((hi[:, None] << U(15)) | lo).ravel()
    for j in range(1, 30):
        x = x[x <= rot(x, j, 30)]
    m = lm[x & U(32767)] | hm[x >> U(15)]
    parts.extend((m, m | U(1)))
reps = np.concatenate(parts)
sizes = pop(reps)
choose = np.array([[math.comb(i, j) for j in range(32)] for i in range(32)],
                  dtype=np.int64)
pow2 = np.array([1 << i for i in range(32)], dtype=np.int64)
expected = [49, 54, 62, 70, 79, 87, 87, 95, 95, 97, 97, 112, 140, 356,
            1107, 811, 187, 38]
pending = {}
for c in range(10, 28):
    a = reps[sizes == c]
    pending[c] = []
    for pos in range(0, len(a), 32768):
        v = a[pos:pos + 32768]
        d = np.array([pop(v & rot(v, s, 31)) for s in range(1, 16)])
        keep = 3 * pow2[d].sum(axis=0) > (1 << c)
        v, d = v[keep], d[:, keep]
        if len(v):
            ub = sum(np.minimum(choose[c, k], choose[d, k].sum(axis=0))
                     for k in range(c + 1))
            pending[c].extend(map(int, v[3 * ub > (1 << c)]))
    pending[c].sort()
    assert len(pending[c]) == expected[c - 10]
print("Rebuilt all 3623 pending classes.", flush=True)

def windows(mask):
    support = [i for i in range(n) if mask >> i & 1]
    return [[(i + t) % n for i in support] for t in range(n)]

def rank(vectors):
    piv = {}
    for v in vectors:
        while v:
            j = v.bit_length()
            if j not in piv:
                piv[j] = v
                break
            v ^= piv[j]
    return len(piv)

def perpendicular(normals, v):
    q = next(h for h in normals if (v & h).bit_count() & 1)
    return [h ^ q if (h & v).bit_count() & 1 else h
            for h in normals if h != q]

def try_basis(incident, k, rng, attempt):
    normals = [[1 << j for j in range(k)] for _ in range(n)]
    order = list(range(n))
    if attempt:
        rng.shuffle(order)
    cols = [0] * n
    for x in order:
        ts = incident[x]
        piv = [0] * k
        other = []
        for t in ts:
            A = normals[t]
            if len(A) != 1:
                other.append(A)
                continue
            e = (A[0] << 1) | 1
            while e > 1:
                j = e.bit_length() - 2
                if not piv[j]:
                    piv[j] = e
                    break
                e ^= piv[j]
            if e == 1:
                return None
        eq = [(1 << j, e >> 1, e & 1) for j, e in enumerate(piv) if e]
        free = [1 << j for j, e in enumerate(piv) if not e]
        if len(free) <= 5:
            pool = [0]
            for bit in free:
                pool += [v | bit for v in pool]
            rng.shuffle(pool)
        else:
            pool = (rng.getrandbits(k) for _ in range(48))
        for v in pool:
            for bit, h, rhs in eq:
                if ((h & v).bit_count() ^ rhs) & 1:
                    v ^= bit
            if all(any((h & v).bit_count() & 1 for h in A) for A in other):
                break
        else:
            return None
        cols[x] = v
        for t in ts:
            normals[t] = perpendicular(normals[t], v)
    return cols

def dual_columns(cols, k):
    normals = [1 << i for i in range(n)]
    for j in range(k):
        row = sum(((v >> j) & 1) << i for i, v in enumerate(cols))
        normals = perpendicular(normals, row)
    assert len(normals) == n - k
    return [sum(((h >> i) & 1) << j for j, h in enumerate(normals))
            for i in range(n)]

rem = []
digest = hashlib.sha256()
sample = None
aps4 = {sum(1 << ((i + j*d) % n) for j in range(4))
        for i in range(n) for d in range(1, n)}
print("c pending tried basis_closed unresolved", flush=True)
for c in range(27, 9, -1):
    b = n - c
    k = min(b, c)
    tried = closed = 0
    for C in pending[c]:
        if time.monotonic() - start > 240:
            rem.append(C)
            continue
        tried += 1
        B = ALL ^ C
        incident = [[] for _ in range(n)]
        for t, w in enumerate(windows(B if b == k else C)):
            for x in w:
                incident[x].append(t)
        rng = random.Random(C)
        for attempt in range(12):
            cols = try_basis(incident, k, rng, attempt)
            if cols is None:
                continue
            if k != b:
                cols = dual_columns(cols, k)
            assert len(cols) == n and all(0 <= v < (1 << b) for v in cols)
            assert all(rank(cols[i] for i in w) == b for w in windows(B))
            digest.update(struct.pack("<32I", C, *cols))
            closed += 1
            if sample is None and b == 4 and B not in aps4:
                sample = ([i for i in range(n) if B >> i & 1], cols)
            break
        else:
            rem.append(C)
    print(c, len(pending[c]), tried, closed, len(pending[c]) - closed,
          flush=True)

print("Rank-verified:", 3623 - len(rem), "remaining:", len(rem))
print("Verified (C,31 columns), u32 little-endian SHA256:", digest.hexdigest())
print("Noninterval sample (B,columns):", sample)
rem.sort(key=lambda C: (C.bit_count(), C))
if len(rem) <= 200:
    print("Remaining C masks (bit i = position i):", rem)
else:
    raw = struct.pack(f"<{len(rem)}I", *rem)
    print("Remaining C masks, little-endian u32, zlib then base85:",
          base64.b85encode(zlib.compress(raw, 9)).decode())
```
