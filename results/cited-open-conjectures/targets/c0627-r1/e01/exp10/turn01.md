```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict
from math import comb
import numpy as np

# First census: all 5x5 caps having fourteen 3s at q=4 (length 42).
# Also test twelve full cells alone: any witness there scales by q/4
# and survives in a cap of q-1 at every dyadic q >= 4.
A = (0, 3, 5, 6, 7)
points = [(a << 3) | b for a in A for b in A]
one = sum(1 << (3*i) for i in range(6))
mod = 3*one
g = [sum(((p >> i) & 1) << (3*i) for i in range(6)) for p in points]

def halves(gs):
    z = np.zeros(1, dtype=np.uint32)
    w = np.zeros(1, dtype=np.uint8)
    for x in gs:
        z = np.concatenate((z, (z+x) & mod))
        w = np.concatenate((w, w+1))
    return z, [np.flatnonzero(w == k).astype(np.uint32)
               for k in range(len(gs)+1)]

zl, L = halves(g[:12])
zh, H = halves(g[12:])

def blocks(k):
    for i, lo in enumerate(L):
        if 0 <= k-i < len(H):
            hi = H[k-i]
            yield ((hi[:, None] << 12) | lo).ravel()

def sums(t):
    return (zl[t & 4095] + zh[t >> 12]) & mod

good = np.zeros(1 << 25, dtype=np.bool_)
for t in blocks(8):
    good[t[sums(t) == 0]] = True  # eight cells, three copies each
for t in blocks(12):
    good[t[(sums(t) & one) == 0]] = True  # twelve cells, two copies each

# A 24-term selection occupying k=9 or 10 cells subtracts deficits
# 0,1,2 from three copies per cell. Enumerate every such selection.
for k in (9, 10):
    by_key = defaultdict(list)
    deficit = 3*k-24
    for nd in range(deficit//2+1):
        ns = deficit-2*nd
        for dbl in combinations(range(25), nd):
            dm = sum(1 << i for i in dbl)
            dz = 0
            for i in dbl:
                dz = (dz+2*g[i]) & mod
            for single in combinations([i for i in range(25) if not (dm >> i & 1)], ns):
                m, z = dm, dz
                for i in single:
                    m |= 1 << i
                    z = (z+g[i]) & mod
                # 3*sum(support)-z = 0 iff sum(support) = -z mod 4.
                by_key[(mod-z+one) & mod].append(m)
    t = np.concatenate(list(blocks(k)))
    z = sums(t)
    order = np.argsort(z, kind="stable")
    t, z = t[order], z[order]
    ends = np.r_[0, np.flatnonzero(z[1:] != z[:-1])+1, len(t)]
    hits = 0
    for l, h in zip(ends[:-1], ends[1:]):
        v = t[l:h]
        ok = np.zeros(len(v), dtype=np.bool_)
        for m in by_key.get(int(z[l]), ()):
            ok |= (v & m) == m
        good[v[ok]] = True
        hits += int(ok.sum())
    print("exact witness supports with", k, "occupied cells:", hits, flush=True)
    del t, z, order, by_key

# Upward closure is exact for domination by the enumerated selections.
for bit in range(25):
    a = good.reshape(-1, 2, 1 << bit)
    a[:, 1, :] |= a[:, 0, :]

samples = {}
for k in (12, 13, 14):
    left, examples = 0, []
    for t in blocks(k):
        miss = t[~good[t]]
        left += len(miss)
        examples.extend(map(int, miss[:max(0, 8-len(examples))]))
    samples[k] = examples
    print("cells", k, "total", comb(25,k), "certified positive",
          comb(25,k)-left, "remaining", left, "sample masks", examples, flush=True)

# For the first unresolved masks, use ALL margins and ALL flow cuts.
sub = np.array([[(b >> i) & 1 for i in range(5)] for b in range(32)])
d = np.array([np.bincount(x, minlength=5)
              for x in combinations_with_replacement(range(5), 6)])
s = np.array([-1, 1, 1, 1, -2])
marg = np.concatenate([4*d+u*s for u in range(4)])
marg = marg[(marg >= 0).all(axis=1)]

def exact(M):
    R = marg[(marg <= M.sum(axis=1)).all(axis=1)]
    C = marg[(marg <= M.sum(axis=0)).all(axis=1)]
    rs, cap = R @ sub.T, sub @ M
    count, first = 0, None
    for c in C:
        # Minimizing the RHS over J gives sum_j min(c_j, M(I,j)).
        ok = (rs <= np.minimum(cap, c).sum(axis=1)).all(axis=1)
        count += int(ok.sum())
        if first is None and ok.any():
            first = (R[np.flatnonzero(ok)[0]].tolist(), c.tolist())
    return count, first

for k, masks in samples.items():
    for m in masks:
        M = np.array([3*((m >> i) & 1) for i in range(25)]).reshape(5,5)
        print("all-cut check", k, m, exact(M), flush=True)
```
