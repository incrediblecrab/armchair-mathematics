```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import itertools
from collections import Counter
import numpy as np

n = 17
pairs = list(itertools.combinations(range(n), 2))
u, v = np.array(pairs).T
d = np.minimum(v-u, n-(v-u))
Q = []
labels = []
for start in range(n):
    for lens in ((4,4,3,3,3), (4,3,4,3,3)):
        block = np.empty(n, dtype=int)
        p = start
        for b, size in enumerate(lens):
            block[np.arange(p, p+size) % n] = b
            p += size
        C = (block[u] != block[v]) & (d < 3)
        I = (block[u] == block[v]) & (d >= 3)
        assert (C.sum(), I.sum()) == (15, 2)
        Q.append(3*C.astype(int) - 13*I.astype(int))
        labels.append((start, lens))
Q = np.array(Q)
assert len(np.unique(Q,axis=0)) == 34
keep = np.any(Q != 0, axis=0)
u, v, Q = u[keep], v[keep], Q[:,keep]

# w = 1 + t * 1_S, t >= 0. Check if one placement has all
# nonnegative coefficients, certifying every t for this S at once.
certs = Counter()
best = 10**9
arg = None
for lo in range(0, 1 << n, 2048):
    masks = np.arange(lo, lo+2048)
    X = (masks[:,None] >> np.arange(n)) & 1
    lin = (X[:,u] + X[:,v]) @ Q.T
    quad = (X[:,u] * X[:,v]) @ Q.T
    counts = ((lin >= 0) & (quad >= 0)).sum(axis=1)
    certs.update(map(int, counts))
    vals = quad.max(axis=1)
    if vals.min() < best:
        j = np.argmin(vals)
        best, arg = int(vals[j]), int(masks[j])
print("placements, uniform unnormalized score:", len(Q), np.unique(Q.sum(axis=1)))
print("binary support minimum of max Q:", best, "mask:", arg)
print("two-level masks uncertified by coefficient test:", certs[0],
      "of", 1 << n, "min #certifying placements:", min(certs))

# Check stronger sufficient certificates on order cones: write w as a
# nonnegative sum of indicators of nested sets. A placement certifies
# the whole cone if every mixed coefficient is nonnegative.
rng = np.random.default_rng(1703)
M = np.zeros((34,n,n), dtype=np.int64)
M[:,u,v] = M[:,v,u] = Q
bad = None
hist = Counter()
for _ in range(3000):
    perm = rng.permutation(n)
    mixed = M[:,perm,:][:,:,perm].cumsum(axis=1).cumsum(axis=2)
    num = int((mixed.min(axis=(1,2)) >= 0).sum())
    hist[num] += 1
    if not num and bad is None:
        bad = perm.tolist()
print("random order cones with no single coefficient certificate:", hist[0],
      "of 3000; first descending order:", bad)

# Integer, multiscale masses; exact comparisons, no floating eigensolver.
for typ in ("powers", "sparse", "ordinary"):
    minratio = None
    witness = None
    for _ in range(120):
        if typ == "ordinary":
            X = rng.integers(1, 21, size=(512,n))
        else:
            X = 1 << rng.integers(0, 15, size=(512,n))
            if typ == "sparse":
                X *= rng.random(X.shape) < 0.65
        vals = (X[:,u] * X[:,v]) @ Q.T
        mx = vals.max(axis=1)
        if mx.min() < 0:
            i = int(mx.argmin())
            witness = X[i].tolist(), int(mx[i])
            break
        den = np.maximum(1, X.sum(axis=1))**2
        i = int(np.argmin(mx / den))
        r = (int(mx[i]), int(den[i]))
        if minratio is None or r[0]*minratio[1] < r[1]*minratio[0]:
            minratio = r
    print(typ, "strict partition failure:", witness, "smallest sampled max Q / mass²:", minratio)
```
