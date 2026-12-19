```python
import numpy as np
from itertools import combinations_with_replacement
from math import comb

# Two cheap certificates, evaluated on every support before doing flow cuts:
# 8 distinct cells with multiplicity 3q/4, or 12 with multiplicity q/2.
A = (0, 3, 5, 6, 7)
points = [(a << 3) | b for a in A for b in A]
one = sum(1 << (3*i) for i in range(6))
mod = 3*one
g = [sum(((p >> i) & 1) << (3*i) for i in range(6)) for p in points]

def half(gs):
    w = np.zeros(1, dtype=np.uint8)
    z = np.zeros(1, dtype=np.uint32)
    for x in gs:
        w = np.r_[w, w+1]
        z = np.r_[z, (z+x) & mod]
    return w, z

wl, zl = half(g[:15])
wh, zh = half(g[15:])
def chunks():
    for h in range(0, len(wh), 8):
        yield h << 15, (wh[h:h+8, None]+wl).ravel()

good = np.empty(1 << 25, dtype=np.bool_)
base = [0, 0]
for off, w in chunks():
    h = off >> 15
    z = ((zh[h:h+8, None]+zl) & mod).ravel()
    a = (w == 8) & (z == 0)
    b = (w == 12) & ((z & one) == 0)
    base[0] += int(a.sum())
    base[1] += int(b.sum())
    good[off:off+len(w)] = a | b
print("distinct primitive masks (8 triple,12 double):", base, flush=True)
for i in range(25):
    v = good.reshape(-1, 2, 1 << i)
    v[:, 1, :] |= v[:, 0, :]

sizes = (12, 13, 14)
miss = dict.fromkeys(sizes, 0)
for off, w in chunks():
    bad = ~good[off:off+len(w)]
    hist = np.bincount(w[bad], minlength=26)
    for k in sizes:
        miss[k] += int(hist[k])
for k in sizes:
    print("cells, total, certified by two templates, unresolved:",
          k, comb(25,k), comb(25,k)-miss[k], miss[k], flush=True)

# Stratified uniform-support sample from the unresolved sets, not just
# lexicographically early masks. For these do the unrestricted exact test.
rng = np.random.default_rng(20261202)
ranks = {k: np.sort(rng.choice(miss[k], min(64,miss[k]), replace=False))
         for k in sizes}
seen = dict.fromkeys(sizes, 0)
sample = {k: [] for k in sizes}
for off, w in chunks():
    bad = ~good[off:off+len(w)]
    for k in sizes:
        ix = np.flatnonzero(bad & (w == k))
        start = seen[k]
        seen[k] += len(ix)
        r = ranks[k]
        r = r[(r >= start) & (r < seen[k])]
        sample[k].extend((off+ix[r-start]).tolist())

D = np.array([np.bincount(x, minlength=5)
              for x in combinations_with_replacement(range(5), 6)])
s = np.array([-1,1,1,1,-2])
P = np.array([[(b >> i) & 1 for i in range(5)] for b in range(32)])
marg = np.concatenate([4*D+u*s for u in range(4)])
marg = marg[(marg >= 0).all(axis=1)]

def exact4(M):
    R = marg[(marg <= M.sum(axis=1)).all(axis=1)]
    C = marg[(marg <= M.sum(axis=0)).all(axis=1)]
    rs, cap = R @ P.T, P @ M
    n, first = 0, None
    for c in C:
        # Minimizing over all column subsets gives these 32 exact cuts.
        fits = (rs <= np.minimum(cap, c).sum(axis=1)).all(axis=1)
        n += int(fits.sum())
        if first is None and fits.any():
            first = (R[np.flatnonzero(fits)[0]].tolist(), c.tolist())
    return n, first

for k in sizes:
    res = []
    for m in sample[k]:
        M = np.array([3*((m >> i) & 1) for i in range(25)]).reshape(5,5)
        n, first = exact4(M)
        res.append((n,m,first))
    if res:
        res.sort()
        print("all-cut q=4 sample: cells, tested, zero, min/upper-median/max pairs:",
              k, len(res), sum(n == 0 for n,_,_ in res),
              [res[i][0] for i in (0,len(res)//2,-1)], flush=True)
        print("least feasible (pair count, row-major mask, first margins):",
              res[0], flush=True)
        print("all zero masks:", [m for n,m,_ in res if n == 0], flush=True)
```
