```python
from math import comb, prod
from pathlib import Path
import shutil
import tempfile
import time
import numpy as np

t0 = time.monotonic()
p = 998244353
points = (3, 9)
L = [[0] + [pow((1 - pow(q, k, p)) % p, -1, p) for k in range(1, 31)]
     for q in points]
den = tuple(prod(1 - pow(q, k, p) for k in range(1, 31)) % p for q in points)
assert all(den)

# Before factor s is inserted, gf[s-1] counts the possible child multisets
# of a rooted s-vertex tree. After factor 14, gf[29] counts unique centroids.
gf = [1] + [0] * 29
r = [0]
for s in range(1, 15):
    r.append(gf[s - 1])
    gf = [sum(gf[d - j*s] * comb(r[s] + j - 1, j)
              for j in range(d // s + 1)) for d in range(30)]
r.append(gf[14])
U, B = gf[29], comb(r[15] + 1, 2)
assert U + B == 14830871802
print("unique_centroid", U, "two_centroids", B, "total", U+B,
      "D30(3),D30(9)", den, flush=True)

# F[n][i,a,k] is [z^k] F for rooted type i at evaluation point a.
# Rooted codes use 1 to open a vertex and 0 to close it. Children are
# ordered by (order, local type index). Remove the last child to get a
# unique smaller base; 'last' permits repetition but not permutations.
ell = np.array(L, dtype=np.uint64)
F = {1: np.array([[[0, 1], [0, 1]]], dtype=np.uint64)}
code = {1: np.array([2], dtype=np.uint64)}
mx = {1: np.array([0], dtype=np.uint8)}
last = {1: np.array([0], dtype=np.int32)}
H = {}
for n in range(1, 16):
    if n > 1:
        f = np.zeros((r[n], 2, n+1), dtype=np.uint64)
        ids = np.empty(r[n], dtype=np.uint64)
        m = np.empty(r[n], dtype=np.uint8)
        jmax = np.empty(r[n], dtype=np.int32)
        pos = 0
        for s in range(1, n):
            b = n-s
            for i in np.flatnonzero(mx[b] <= s):
                j = int(last[b][i]) if mx[b][i] == s else 0
                end = pos + r[s]-j
                dest = f[pos:end]
                for k in range(1, b+1):
                    dest[:, :, k:k+s+1] += F[b][i, :, k][None, :, None] * H[s][j:]
                dest %= p
                prefix = (int(code[b][i]) >> 1) << (2*s+1)
                ids[pos:end] = np.uint64(prefix) | (code[s][j:] << np.uint64(1))
                m[pos:end] = s
                jmax[pos:end] = np.arange(j, r[s], dtype=np.int32)
                pos = end
        assert pos == r[n] and len(np.unique(ids)) == pos
        F[n], code[n], mx[n], last[n] = f, ids, m, jmax
    h = (p - F[n]) % p
    h[:, :, 0] = (F[n] * ell[:, :n+1]).sum(axis=2, dtype=np.uint64) % p
    H[n] = h

work = Path(tempfile.mkdtemp(prefix="ps30-", dir="."))
with (work / "catalog.npz").open("xb") as file:
    np.savez(file, **{f"f{n}": f.astype(np.uint32) for n, f in F.items()},
             **{f"c{n}": c for n, c in code.items()})
print("catalog", str(work), "rooted_counts", r[1:], "disk_free_GiB",
      shutil.disk_usage(work).free // 2**30, "C++", bool(shutil.which("c++")),
      "catalog_seconds", round(time.monotonic()-t0, 2), flush=True)

# Join A's root to B's root: S_A S_B - L(F_A F_B).
# For fixed A this is a dot product against B's nonconstant coefficients.
# All dot products have <=16 products of residues, so uint64 is exact.
def joined(A, bs, start=0):
    out = []
    for a in range(2):
        f = list(map(int, A[a]))
        sa = sum(f[i]*L[a][i] for i in range(1, len(f))) % p
        w = np.array([(sa*L[a][k] - sum(f[i]*L[a][i+k]
                      for i in range(1, len(f)))) % p
                      for k in range(1, bs+1)], dtype=np.uint64)
        out.append((F[bs][start:, a, 1:] @ w) % p)
    return (out[0] << np.uint64(30)) | out[1]

# Pool both centroid classes in a first recoverable slice: every (14,1^15)
# tree, plus every unordered pair of order-15 halves with smaller index <32.
star = [[0] + [(comb(15, j) * (-1)**j * pow(L[a][1], 15-j, p)) % p
               for j in range(16)] for a in range(2)]
blocks = [joined(star, 14)] + [joined(F[15][i], 15, i) for i in range(32)]
offsets = np.cumsum([0] + [len(x) for x in blocks])
keys = np.concatenate(blocks)
del blocks
order = np.argsort(keys)
sk = keys[order]
first = sk >> np.uint64(30)
ends = np.r_[0, np.flatnonzero(first[1:] != first[:-1])+1, len(first)]
sizes = np.diff(ends)
first_pairs = int((sizes*(sizes-1)//2).sum())
ends = np.r_[0, np.flatnonzero(sk[1:] != sk[:-1])+1, len(sk)]
sizes = np.diff(ends)
joint_pairs = int((sizes*(sizes-1)//2).sum())
print("pooled_slice", len(keys), "unique_centroid", r[14],
      "first_point_tied_pairs", first_pairs, "joint_tied_pairs", joint_pairs)
def decode_row(row):
    block = int(np.searchsorted(offsets, row, side="right")-1)
    j = row-int(offsets[block])
    if block == 0:
        return ("join_rooted_codes", int("1"+"10"*15+"0", 2), int(code[14][j]))
    i = block-1
    return ("join_rooted_codes", int(code[15][i]), int(code[15][i+j]))
for g in np.flatnonzero(sizes > 1):
    lo, hi = ends[g:g+2]
    key = int(sk[lo])
    print("joint_tie", (key >> 30, key % 2**30),
          [decode_row(int(row)) for row in order[lo:hi]])
print("elapsed_seconds", round(time.monotonic()-t0, 2))
```
