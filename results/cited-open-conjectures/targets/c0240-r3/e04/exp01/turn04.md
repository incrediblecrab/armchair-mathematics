```python
import time, math, hashlib
from collections import Counter
import numpy as np

n = 18
N = 1 << n
U = N - 1
L = 1 << 34
start = time.monotonic()
words = np.arange(N, dtype=np.int32)
canon = words.copy()
for t in range(1, n):
    canon = np.minimum(canon, ((words << t) & U) | (words >> (n-t)))
reps, oid, lengths = np.unique(canon, return_inverse=True, return_counts=True)
oid = oid.ravel().astype(np.int32)
sizes = np.array([int(x).bit_count() for x in reps])
best = reps.copy()
for a in range(2, n):
    if math.gcd(a, n) == 1:
        image = np.zeros_like(reps)
        for i in range(n):
            image |= ((reps >> i) & 1) << ((a*i) % n)
        best = np.minimum(best, canon[image])
ordered = np.argsort(oid, kind="stable")
starts = np.r_[0, np.cumsum(lengths)[:-1]]

def subsets(mask):
    a = np.zeros(1 << mask.bit_count(), dtype=np.int32)
    k = 1
    while mask:
        bit = mask & -mask
        a[k:2*k] = a[:k] | bit
        k *= 2
        mask ^= bit
    return a

def butterfly(v, mode):
    v = v.copy()
    k = 1
    while k < len(v):
        a = v.reshape(-1, 2*k)
        x, y = a[:, :k], a[:, k:]
        if mode == "walsh":
            z = x - y
            x += y
            y[:] = z
        elif mode == "zeta":
            x += y
        else:
            x -= y
        k *= 2
    return v

def certificate(D):
    faces, outside = subsets(D), subsets(U ^ D)
    m, h = len(faces), len(outside)
    I = oid[outside[:, None] | faces]
    bad = np.unique(I[:, 0])
    pat = np.zeros(N, dtype=np.int32)
    for j, i in enumerate(i for i in range(n) if D >> i & 1):
        pat |= ((words >> i) & 1) << j
    ordered_pat = pat[ordered]
    faceid = oid[faces]
    k = np.bincount(faceid, minlength=len(reps))[faceid] * (n // lengths[faceid])
    # On a Walsh character indexed by S in D, the full orbit projection
    # Gram operator has eigenvalue h*k(S)/n on its invariant range.
    multiplier = n / (m * h * k.astype(float))
    target = np.ones(m)
    target[0] = 0
    w = np.full(len(reps), 1/h)
    w[bad] = 0
    for it in range(101):
        if it in (0, 2, 4, 8, 12, 20, 32, 48, 72, 100):
            z = np.rint(L*w).astype(np.int64)
            e = np.full(m, L, dtype=np.int64)
            e[0] = 0
            e -= z[I].sum(axis=0)
            moments = butterfly(e[::-1], "zeta")
            om = np.zeros(len(reps), dtype=np.int64)
            om[faceid] = moments
            assert np.array_equal(om[faceid], moments)
            corr = butterfly(om[oid], "mobius")
            z += corr[U ^ reps]
            if z.min() >= 0 and z.max() <= L and not z[bad].any():
                z[0] = L
                assert np.all(z[I].sum(axis=0) == L)
                assert int(z @ lengths) == m*L
                return it, z
        e = target - w[I].sum(axis=0)
        y = butterfly(butterfly(e, "walsh") * multiplier, "walsh")
        w += np.add.reduceat(y[ordered_pat], starts) / lengths
        np.maximum(w, 1/(128*h), out=w)
        w[bad] = 0
    return None, None

for d in (9, 8, 10, 7, 11, 6, 12, 13, 14, 15, 16, 17):
    cases = reps[(sizes == d) & (best == reps)]
    stats, failed = Counter(), []
    digest = hashlib.sha256()
    for j, D in enumerate(map(int, cases)):
        it, q = certificate(D)
        if q is None:
            failed.append(D)
        else:
            stats[it] += 1
            digest.update(D.to_bytes(3, 'little') + q.astype('<i8').tobytes())
        if time.monotonic() - start > 240:
            break
    print("n,d,processed,total,verified by iteration,unresolved,digest,seconds:",
          n, d, j+1, len(cases), dict(sorted(stats.items())), failed,
          digest.hexdigest(), round(time.monotonic()-start, 1), flush=True)
    if time.monotonic() - start > 240:
        break
```
