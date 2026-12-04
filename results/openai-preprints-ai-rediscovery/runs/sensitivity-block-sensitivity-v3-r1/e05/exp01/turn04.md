```python
import numpy as np
from collections import Counter
from fractions import Fraction
from math import lcm
from scipy.optimize import linprog

# Generate representatives and check their LP certificates in the same process.
G = [[0]]
for _ in range(4):
    G = [p + [x ^ a for x in p] for p in G for a in range(1,16) if a not in p]
G = np.array(G, dtype=np.uint16)
assert G.shape == (20160,16)
invG = np.argsort(G, axis=1).astype(np.uint16)

def images(m, perms):
    out = np.zeros(len(perms), dtype=np.uint32)
    for i in range(16):
        if int(m) >> i & 1:
            out |= np.uint32(1) << perms[:,i].astype(np.uint32)
    return out

def move(m, perm):
    out = np.zeros_like(m)
    for i,j in enumerate(perm):
        out |= ((m >> i) & 1) << int(j)
    return out

base = np.full(65536,-1,dtype=np.int32)
transporter = np.zeros(65536,dtype=np.uint16)
stab, reps = [], []
for m in range(0,65536,2):
    if base[m] >= 0: continue
    orbit = images(m,G)
    distinct, idx = np.unique(orbit, return_index=True)
    base[distinct] = len(reps)
    transporter[distinct] = idx
    stab.append(G[orbit == m])
    reps.append(m)
assert len(reps) == 46

masks16 = np.arange(65536,dtype=np.uint32)
tr = masks16.copy()
for a in range(1,16):
    tr = np.minimum(tr, move(masks16, [x^a for x in range(16)]))
trreps = np.unique(tr)
second = np.full((46,65536),-1,dtype=np.int32)
extension = []
for k,(m,H) in enumerate(zip(reps,stab)):
    lut = second[k]
    for h in trreps:
        if lut[h] >= 0: continue
        orb = tr[images(h,H)]
        assert h == orb.min()
        lut[orb] = h
        extension.append(int(m) | int(h)<<16)
    lut[:] = lut[tr]
    assert lut.min() >= 0
ext = np.array(extension,dtype=np.uint32)
canon = ext.copy()
for a in range(1,32):
    dot = lambda x: (x & a).bit_count()%2
    p = [0]
    for x in range(1,32):
        if not dot(x) and x not in p:
            p += [x ^ y for y in p]
    z = next(x for x in range(1,32) if dot(x))
    masks = move(ext,np.argsort(p+[z^y for y in p]))
    lo, hi = masks & 65535, masks >> 16
    perm = invG[transporter[lo]]
    him = np.zeros_like(hi)
    for i in range(16):
        him |= ((hi >> i)&1) << perm[:,i]
    b = base[lo]
    new = np.array(reps,dtype=np.uint32)[b] | (second[b,him].astype(np.uint32)<<16)
    canon = np.minimum(canon,new)
R = np.unique(canon)
assert len(R) == 1372

x = np.arange(32)
hist = Counter()
exceptions = []
top = []
for m in map(int, R):
    g = (m >> x) & 1
    B = (g[x[:,None] ^ x[None,1:]] != g[:,None]).astype(int)
    active = B.any(axis=0)
    if not active.any():
        hist[Fraction(0)] += 1
        continue
    B = B[:,active]
    c = 1 + g[1:][active]
    sol = linprog(np.ones(32), A_ub=-B.T, b_ub=-c, method="highs")
    assert sol.success
    d = [Fraction(float(t)).limit_denominator(10**6) for t in sol.x]
    den = lcm(*(v.denominator for v in d))
    w = [int(v*den) for v in d]
    assert min(w) >= 0
    assert all(sum(w[i] for i in np.flatnonzero(col)) >= den*int(cost)
               for col,cost in zip(B.T,c))
    k = Fraction(sum(w),2*den)
    hist[k] += 1
    top.append((k,m))
    if k > 2:
        exceptions.append((str(k),hex(m)))
print("rank 5:",len(R),"orbits; largest certified factors with counts:",
      [(str(k),hist[k]) for k in sorted(hist,reverse=True)[:12]])
print("maximizers:",[hex(m) for k,m in top if k == max(hist)][:20])
print("above 2:",len(exceptions),exceptions[:100])
```
