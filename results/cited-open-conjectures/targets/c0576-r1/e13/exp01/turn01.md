```python
import itertools as it
import math
import os
import tempfile
from collections import Counter
import numpy as np

# Standard form: the 50 columns are eight point slacks, 28 lines, 14 planes.
F = [m for n in (1, 2, 4) for m in range(1, 256)
     if m.bit_count() == n and
     (n != 4 or np.bitwise_xor.reduce([p for p in range(8) if m >> p & 1]) == 0)]
assert len(F) == 50
index = {f: i for i, f in enumerate(F)}
A = np.array([[(f >> p) & 1 for f in F] for p in range(8)], dtype=np.int64)
G = []
for x, y, z in it.permutations(range(1, 8), 3):
    if z == x ^ y:
        continue
    for t in range(8):
        g = [t ^ (x if p & 1 else 0) ^ (y if p & 2 else 0) ^ (z if p & 4 else 0)
             for p in range(8)]
        G.append([index[sum(1 << g[p] for p in range(8) if f >> p & 1)] for f in F])
G = np.array(G, dtype=np.uint8)
assert G.shape == (1344, 50)
bits = np.array([1 << (49-i) for i in range(50)], dtype=np.uint64)
images = np.ascontiguousarray(bits[G].T)
vertices, seen_support = {}, set()
basis_count = nonsingular = feasible = 0

def solve_batch(batch):
    global basis_count, nonsingular, feasible
    ids = np.asarray(batch, dtype=np.int16)
    basis_count += len(ids)
    M = np.empty((len(ids), 8, 9), dtype=np.int64)
    M[:, :, :8] = A.T[ids].transpose(0, 2, 1)
    M[:, :, 8] = 1
    prev = np.ones(len(ids), dtype=np.int64)
    # Fraction-free Gauss-Jordan. Entries are signed minors of a 0/1
    # matrix of order at most eight, so all products fit comfortably in int64.
    for j in range(8):
        r = np.arange(len(ids))
        pick = j + (M[:, j:, j] != 0).argmax(axis=1)
        ok = M[r, pick, j] != 0
        if not ok.all():
            M, ids, prev, pick = M[ok], ids[ok], prev[ok], pick[ok]
            if not len(ids):
                return
            r = np.arange(len(ids))
        old = M[:, j, :].copy()
        M[:, j, :] = M[r, pick, :]
        M[r, pick, :] = old
        row = M[:, j, :].copy()
        pivot = row[:, j].copy()
        N = pivot[:, None, None]*M - M[:, :, j, None]*row[:, None, :]
        M = N // prev[:, None, None]
        M[:, j, :] = row
        prev = pivot
    nonsingular += len(ids)
    nums = M[:, :, 8] * np.sign(prev)[:, None]
    ok = (nums >= 0).all(axis=1)
    feasible += int(ok.sum())
    for ii, nn, dd in zip(ids[ok], nums[ok], abs(prev[ok])):
        sel = nn > 0
        S = tuple(map(int, ii[sel]))
        if S in seen_support:
            continue
        seen_support.add(S)
        ims = np.bitwise_or.reduce(images[list(S)], axis=0)
        g = int(ims.argmax())
        key = int(ims[g])
        if key in vertices:
            continue
        v = np.zeros(50, dtype=np.int64)
        v[G[g, list(S)]] = nn[sel]
        d = math.gcd(int(dd), *map(int, nn[sel]))
        q = int(dd) // d
        v //= d
        assert np.all(A @ v == q) and v.min() >= 0
        vertices[key] = (q, v)

# Lexicographically first bases suffice. Every prefix of such a sorted
# basis is also first in its orbit; every vertex extends to some basis.
batch = []
def visit(prefix, start, mask, im, covered):
    n = len(prefix)
    for i in range(start, 50 - (8-n) + 1):
        cov = covered | F[i]
        if n == 7 and cov != 255:
            continue
        nm = mask | bits[i]
        ni = im | images[i]
        if ni.max() > nm:
            continue
        new = prefix + (i,)
        if n == 7:
            batch.append(new)
            if len(batch) == 2048:
                solve_batch(batch)
                batch.clear()
        else:
            visit(new, i+1, nm, ni, cov)

visit((), 0, np.uint64(0), np.zeros(len(G), dtype=np.uint64), 0)
if batch:
    solve_batch(batch)

Q = np.array([q for q, v in vertices.values()], dtype=np.int32)
W = np.array([v for q, v in vertices.values()], dtype=np.int32)
S = W[:, :8].sum(axis=1)
K = (3*S - 1)//4  # inclusive max k; -1 means no obstruction
path = tempfile.mkdtemp(prefix="ag32_pack_", dir=".")
np.savez_compressed(os.path.join(path, "vertices.npz"), F=F, G=G, Q=Q, W=W)
print("artifact:", path)
print("covering basis orbits, nonsingular, feasible:", basis_count, nonsingular, feasible)
print("vertex orbits, obstruction orbits, (orbit,k) slices:",
      len(Q), int((K >= 0).sum()), int((K+1).sum()))
print("q : [all orbits, positive-slack orbits, allowed slices]")
for q in sorted(set(Q)):
    which = Q == q
    print(int(q), [int(which.sum()), int((which & (K >= 0)).sum()), int((K[which]+1).sum())])
print("positive-slack orbits by number of slack points:",
      sorted(Counter(map(int, (W[K >= 0, :8] > 0).sum(axis=1))).items()))
print("integral obstruction types (lines, planes, slack points, kmax):",
      sorted(Counter((int((v[8:36]>0).sum()), int((v[36:]>0).sum()),
                      int(v[:8].sum()), int(k))
                     for q,v,k in zip(Q,W,K) if q == 1 and k >= 0).items()))
```
