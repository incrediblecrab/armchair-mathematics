```python
import time, hashlib
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix

n = 17
N = 1 << n
U = N - 1
L = 1 << 36  # common denominator for every orbit weight
words = np.arange(N, dtype=np.int32)
canon = words.copy()
for t in range(1, n):
    canon = np.minimum(canon, ((words << t) & U) | (words >> (n-t)))
reps, oid = np.unique(canon, return_inverse=True)
oid = oid.ravel()
wt = np.array([int(x).bit_count() for x in reps])

def affine_reps(d):
    x = reps[wt == d]
    best = x.copy()
    for a in range(2, n):
        y = np.zeros_like(x)
        for i in range(n):
            y |= ((x >> i) & 1) << ((a*i) % n)
        best = np.minimum(best, canon[y])
    return list(map(int, x[x == best]))

def certificate(D):
    pos = [i for i in range(n) if D >> i & 1]
    d = len(pos)
    m, h = 1 << d, 1 << (n-d)
    pat = np.zeros(N, dtype=np.int32)
    for j, i in enumerate(pos):
        pat |= ((words >> i) & 1) << j
    bad = np.zeros(len(reps), dtype=bool)
    bad[oid[pat == 0]] = True
    good = np.flatnonzero(~bad)
    A = coo_matrix((np.ones(N, dtype=np.int64), (pat, oid)),
                   shape=(m, len(reps))).tocsc()[:, good].tocsr()
    T = A.T.tocsr()
    b = np.full(m, L, dtype=np.int64)
    b[0] = 0  # orbit {0} has already supplied L here

    # An integer triangular correction basis: the orbit of the vector
    # with zero set S corrects the zero-on-S marginal with diagonal 1.
    idx = {int(o): j for j, o in enumerate(good)}
    basis = []
    seen = set()
    patterns = np.arange(m)
    for s in sorted(range(m-1), key=lambda x: (-x.bit_count(), x)):
        S = sum(1 << i for j, i in enumerate(pos) if s >> j & 1)
        j = idx[int(oid[U ^ S])]
        if j in seen:
            continue
        seen.add(j)
        lo, hi = T.indptr[j:j+2]
        basis.append((j, patterns[(patterns & s) == 0],
                      T.indices[lo:hi], T.data[lo:hi]))

    def correct(w):
        e = b - A @ w
        z = w.copy()
        for j, rows, patterns_j, counts in basis:
            delta = e[rows].sum()
            z[j] += delta
            e[patterns_j] -= delta * counts
        assert not e.any()
        if z.min() < 0:
            return None
        assert z.max() <= L and np.array_equal(A @ z, b)
        full = np.zeros(len(reps), dtype=np.int64)
        full[0], full[good] = L, z
        assert int(full @ np.bincount(oid)) == m*L
        return full

    w = np.full(len(good), L//h, dtype=np.int64)
    prev = w.copy()
    step, floor = n*h, L//(64*h)
    for it in range(201):
        if it % 8 == 0:
            q = correct(w)
            if q is not None:
                return it, q
        y = w + (4*(w-prev))//5
        w, prev = np.maximum(floor, y + (T @ (b-A @ y) + step//2)//step), w
    return None, None

start = time.monotonic()
cases = {d: affine_reps(d) for d in (8, 9)}
print("affine class counts:", {d: len(v) for d,v in cases.items()}, flush=True)
stats = {8: Counter(), 9: Counter()}
fail = {8: [], 9: []}
dig = hashlib.sha256()
for i in range(max(map(len, cases.values()))):
    for d in (8, 9):
        if i >= len(cases[d]):
            continue
        D = cases[d][i]
        it, q = certificate(D)
        if q is None:
            fail[d].append(D)
        else:
            stats[d][it] += 1
            dig.update(D.to_bytes(3, "little"))
            dig.update(q.astype("<i8").tobytes())
            if i in (0, 3):
                print("sample: D, iterations, positive orbits, denominator, digest =",
                      [j for j in range(n) if D >> j & 1], it,
                      np.count_nonzero(q), L,
                      hashlib.sha256(q.astype("<i8").tobytes()).hexdigest(), flush=True)
    if (i+1) % 20 == 0:
        print("classes processed per size:", i+1, "seconds:",
              round(time.monotonic()-start, 1), flush=True)
    if time.monotonic()-start > 240:
        break
print("processed per size:", i+1)
print("exact certificates by size and iteration:", stats)
print("uncertified masks (not proven infeasible):", fail)
print("combined exact witness digest:", dig.hexdigest())
```
