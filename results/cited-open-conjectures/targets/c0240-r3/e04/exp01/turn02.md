```python
import hashlib, time
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix

n = 17
N = 1 << n
U = N - 1
L = 1 << 32
words = np.arange(N, dtype=np.int32)
canon = words.copy()
for t in range(1, n):
    canon = np.minimum(canon, ((words << t) & U) | (words >> (n-t)))
reps, oid, lengths = np.unique(canon, return_inverse=True, return_counts=True)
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

def upper_transform(x, inverse=False):
    k = 1
    while k < x.size:
        a = x.reshape(-1, 2*k)
        if inverse:
            a[:, :k] -= a[:, k:]
        else:
            a[:, :k] += a[:, k:]
        k *= 2

def certificate(D):
    pos = [i for i in range(n) if D >> i & 1]
    d = len(pos)
    m, h = 1 << d, 1 << (n-d)
    pat = np.zeros(N, dtype=np.int32)
    packed = np.arange(m, dtype=np.int32)
    faces = np.zeros(m, dtype=np.int32)
    for j, i in enumerate(pos):
        pat |= ((words >> i) & 1) << j
        faces |= ((packed >> j) & 1) << i
    bad = np.zeros(len(reps), dtype=bool)
    bad[oid[pat == 0]] = True
    good = np.flatnonzero(~bad)
    A = coo_matrix((np.ones(N, dtype=np.int64), (pat, oid)),
                   shape=(m, len(reps))).tocsc()[:, good].tocsr()
    T = A.T.tocsr()
    b = np.full(m, L, dtype=np.int64)
    b[0] = 0

    # Extend the residual zero-set marginals by rotation on faces of D,
    # and by zero on nonfaces. Boolean Mobius inversion then supplies
    # one exact correction for the individual weights on the full cube.
    def repair(w):
        moments = (b - A @ w)[::-1].copy()
        upper_transform(moments)
        orbit_mom = np.zeros(len(reps), dtype=np.int64)
        orbit_mom[oid[faces]] = moments
        assert np.array_equal(orbit_mom[oid[faces]], moments)
        adj = orbit_mom[oid]
        upper_transform(adj, inverse=True)
        z = w + adj[U ^ reps[good]]
        if z.min() < 0 or z.max() > L:
            return None
        assert np.array_equal(A @ z, b)
        full = np.zeros(len(reps), dtype=np.int64)
        full[0], full[good] = L, z
        assert int(full @ lengths) == m * L
        return full

    w = np.full(len(good), L//h, dtype=np.int64)
    prev = w.copy()
    step = h * lengths[good]
    for it in range(257):
        if it in (0, 8, 24, 48, 80, 128, 192, 256):
            q = repair(w)
            if q is not None:
                return it, q
        y = w + (4*(w-prev))//5
        w, prev = np.maximum(0, y + (T @ (b-A @ y) + step//2)//step), w
    return None, None

start = time.monotonic()
digest = hashlib.sha256()
for d in (1, 16, 2, 15, 3, 14, 4, 13, 5, 12, 6, 11, 7, 10):
    cases = affine_reps(d)
    stats, failed = Counter(), []
    for j,D in enumerate(cases):
        it, q = certificate(D)
        if q is None:
            failed.append(D)
        else:
            stats[it] += 1
            digest.update(D.to_bytes(3, 'little') + q.astype('<i8').tobytes())
        if time.monotonic() - start > 240:
            break
    print("d, processed/total, verified by iteration, unresolved decimal D:",
          d, (j+1, len(cases)), dict(sorted(stats.items())), failed, flush=True)
    if time.monotonic() - start > 240:
        break
print("sha256 of exact witnesses in traversal order:", digest.hexdigest())
```
