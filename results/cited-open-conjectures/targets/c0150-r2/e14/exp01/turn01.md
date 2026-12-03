```python
from math import comb, prod
from hashlib import sha256
from time import monotonic
import numpy as np

start = monotonic()
p = 998244353
points = (3, 9)
den = tuple(prod(1 - pow(q, j, p) for j in range(1, 33)) % p for q in points)
assert all(den)
print("D32(3), D32(9) mod p:", den, flush=True)
W = [[0] + [pow((1 - pow(q, j, p)) % p, -1, p) for j in range(1, 33)]
     for q in points]

# Count the entire search space independently of the fingerprint generator.
forest = [1] + [0] * 31
R = [0]
for k in range(1, 17):
    R.append(forest[k - 1])
    if k == 16:
        break
    forest = [sum(comb(R[k] + j - 1, j) * forest[s - j*k]
                  for j in range(s // k + 1)) for s in range(32)]
unique_total = forest[31]
double_total = comb(R[16] + 1, 2)
print("unique-centroid, two-centroid, total:",
      unique_total, double_total, unique_total + double_total, flush=True)
assert (unique_total, double_total) == (82270184950, 27702225271)

# Generate every rooted limb through order 16. Remove the last (largest)
# child to obtain a unique smaller trunk. Child order is by (size, table ID).
u64 = np.uint64
code = [None, np.array([2], dtype=u64)]
last_size = [None, np.array([0], dtype=np.int8)]
last_id = [None, np.array([0], dtype=np.int32)]
F = [[None, np.ones((1, 1), dtype=np.uint32)] for _ in points]
S = [[None, np.array([w[1]], dtype=np.uint32)] for w in W]
for n in range(2, 17):
    code.append(np.empty(R[n], dtype=u64))
    last_size.append(np.empty(R[n], dtype=np.int8))
    last_id.append(np.empty(R[n], dtype=np.int32))
    for f in F:
        f.append(np.empty((R[n], n), dtype=np.uint32))
    pos = 0
    for k in range(1, n):
        t = n - k
        eligible = np.flatnonzero(last_size[t] <= k)
        lo = np.where(last_size[t][eligible] == k, last_id[t][eligible], 0)
        counts = R[k] - lo.astype(np.int64)
        m = int(counts.sum())
        if not m:
            continue
        ti = np.repeat(eligible, counts)
        ci = np.arange(m) - np.repeat(np.cumsum(counts) - counts - lo, counts)
        sl = slice(pos, pos + m)
        last_size[n][sl], last_id[n][sl] = k, ci
        code[n][sl] = (((code[t][ti] >> 1) << (2*k)) | code[k][ci]) << 1
        for f, s in zip(F, S):
            x = f[t][ti].astype(u64)
            h = np.empty((m, k + 1), dtype=u64)
            h[:, 0] = s[k][ci]
            h[:, 1:] = p - f[k][ci]
            y = np.zeros((m, n), dtype=u64)
            for i in range(t):
                y[:, i:i+k+1] += x[:, i, None] * h
            f[n][sl] = y % p
        pos += m
    assert pos == R[n] and np.unique(code[n]).size == R[n]
    for f, s, w in zip(F, S, W):
        s.append((f[n].astype(u64) @ np.array(w[1:n+1], dtype=u64) % p
                  ).astype(np.uint32))
del x, h, y
print("rooted counts:", R[1:], flush=True)

# First pooled batch:
# U: two arbitrary limbs of orders a,b and 31-a-b additional singletons,
#    1 <= a <= 7, a <= b <= 15. a=1 includes all one-limb-plus-leaves cases.
# B: all equal halves, and every pair touching one of 32 spaced order-16 IDs.
specs = [("U", a, b) for a in range(1, 8) for b in range(a, 16)]
anchors = np.arange(32, dtype=np.int64) * (R[16] - 1) // 31
other = np.ones(R[16], dtype=bool)
other[anchors] = False
perm16 = np.concatenate((anchors, np.flatnonzero(other)))
uc = sum(R[a]*R[b] if a != b else comb(R[a]+1, 2) for _, a, b in specs)
bc = len(anchors)*R[16] - comb(len(anchors), 2) + R[16] - len(anchors)
print("batch sizes U, B:", uc, bc, flush=True)

def features(kind, k, ids, h):
    x = F[h][k][ids].astype(u64)
    if kind == "B":
        return x
    return np.column_stack((S[h][k][ids], p - x))

def kernel(kind, a, b, w):
    if kind == "B":
        return np.array([[(w[i]*w[j] - w[i+j]) % p for j in range(1, b+1)]
                         for i in range(1, a+1)], dtype=u64)
    m = 31 - a - b
    # L(z H_leaf^m z^d), where H_leaf = 1/(1-q) - z.
    v = [sum((-1)**l * comb(m, l) * pow(w[1], m-l, p) * w[1+d+l]
             for l in range(m+1)) % p for d in range(a+b+1)]
    return np.array([v[i:i+b+1] for i in range(a+1)], dtype=u64)

def batches():
    for kind, a, b in specs + [("B", 16, 16)]:
        left = anchors if kind == "B" else np.arange(R[a])
        right = perm16 if kind == "B" else np.arange(R[b])
        K = [kernel(kind, a, b, w) for w in W]
        G = [(features(kind, a, left, h) @ K[h] % p).T.copy()
             for h in range(2)]
        for off in range(0, len(right), 2048):
            ids = right[off:off+2048]
            X = [features(kind, b, ids, h) for h in range(2)]
            # Every dot product has <=16 terms and 16*p^2 < 2^64.
            v0, v1 = (X[h] @ G[h] % p for h in range(2))
            keys = (v0 << 32) | v1
            for i, li in enumerate(left):
                j = max(0, i-off) if a == b else 0
                if j < len(ids):
                    yield kind, a, b, int(li), ids[j:], keys[j:, i]
            if kind == "B" and off + len(ids) > len(anchors):
                j = max(0, len(anchors) - off)
                z = [(((x[j:] @ k % p) * x[j:]).sum(axis=1, dtype=u64) % p)
                     for x, k in zip(X, K)]
                yield kind, a, b, None, ids[j:], (z[0] << 32) | z[1]

keys = np.empty(uc + bc, dtype=u64)
pos = 0
for _, _, _, _, _, block in batches():
    keys[pos:pos+len(block)] = block
    pos += len(block)
assert pos == len(keys)
keys.sort()

def tied_positions(both):
    out = []
    for i in range(0, len(keys)-1, 1 << 19):
        j = min(len(keys)-1, i + (1 << 19))
        diff = keys[i:j] ^ keys[i+1:j+1]
        hit = np.flatnonzero(diff == 0 if both else diff < (1 << 32))
        if hit.size:
            out.append(hit + i)
    return np.concatenate(out) if out else np.empty(0, dtype=np.int64)

def unordered_pairs(pos):
    if not len(pos):
        return 0
    runs = np.diff(np.r_[0, np.flatnonzero(np.diff(pos) != 1)+1, len(pos)])
    return int((runs*(runs+1)//2).sum())

one, two = tied_positions(False), tied_positions(True)
print("pooled trees:", len(keys), "q=3 tied pairs:", unordered_pairs(one),
      "two-point tied pairs:", unordered_pairs(two))
print("SHA256 of sorted packed residues, little-endian uint64:",
      sha256(keys.astype("<u8", copy=False)).hexdigest())
if len(two):
    wanted = np.unique(keys[two])
    for kind, a, b, li, ids, block in batches():
        for j in np.flatnonzero(np.isin(block, wanted)):
            ri = int(ids[j])
            value = int(block[j])
            limbs = (int(code[a][ri if li is None else li]), int(code[b][ri]))
            encoding = tuple(sorted(limbs + ((2,)*(31-a-b) if kind == "U" else ())))
            print("RETAIN", (value >> 32, value & 0xffffffff), kind, encoding)
print("unexamined classes:", unique_total + double_total - len(keys),
      "elapsed seconds:", round(monotonic()-start, 2))
```
