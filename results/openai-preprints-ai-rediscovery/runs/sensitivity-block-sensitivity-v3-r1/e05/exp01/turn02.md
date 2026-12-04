```python
import numpy as np
from collections import Counter

# Generate GL(4,2) as lists of images of the sixteen vectors.
def extend(rows, n):
    return [p + [x ^ a for x in p] for p in rows for a in range(1,n) if a not in p]
rows = [[0]]
for _ in range(4):
    rows = extend(rows, 16)
G = np.array(rows, dtype=np.uint16)
assert G.shape == (20160,16)
def images(m, perms):
    out = np.zeros(len(perms),dtype=np.uint32)
    for i in range(perms.shape[1]):
        if int(m) >> i & 1:
            out |= np.left_shift(np.uint32(1),perms[:,i].astype(np.uint32))
    return out

invG = np.argsort(G,axis=1).astype(np.uint16)
base = np.full(65536,-1,dtype=np.int32)
transporter = np.zeros(65536,dtype=np.uint16)
stab = []
reps = []
for m in range(0,65536,2):
    if base[m] >= 0: continue
    orbit = images(m,G)
    distinct, idx = np.unique(orbit,return_index=True)
    base[distinct] = len(stab)
    transporter[distinct] = idx
    stab.append(G[orbit == m])
    reps.append(m)
assert len(reps) == 46

masks16 = np.arange(65536,dtype=np.uint32)
def fixed_image(m, perm):
    v = np.zeros_like(m)
    for i,j in enumerate(perm):
        v |= ((m >> i) & 1) << int(j)
    return v
tr = masks16.copy()
for a in range(1,16):
    tr = np.minimum(tr, fixed_image(masks16, [x^a for x in range(16)]))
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
# Try every hyperplane as base. In each, move its slice to the GL4 rep,
# then canonicalize the other slice by the affine stabilizer of the first.
for a in range(1,32):
    dot = lambda x: (x & a).bit_count()%2
    p = [0]
    for x in range(1,32):
        if not dot(x) and x not in p:
            p += [x ^ y for y in p]
    z = next(x for x in range(1,32) if dot(x))
    basis_order = p+[z^y for y in p]
    moved = fixed_image(ext,np.argsort(basis_order))
    lo, hi = moved & 65535, moved >> 16
    perm = invG[transporter[lo]]
    him = np.zeros_like(hi)
    for i in range(16):
        him |= ((hi >> i)&1) << perm[:,i]
    b = base[lo]
    new = np.array(reps,dtype=np.uint32)[b] | (second[b,him].astype(np.uint32)<<16)
    canon = np.minimum(canon,new)

R = np.unique(canon)
assert np.all((R & 1)==0)
print("GL4 + affine-extension reps",len(ext),"GL5 reps",len(R))
print("weight enumerator", sorted(Counter(int(x).bit_count() for x in R).items()))
np.save("syndrome_rank5_representatives.npy",R)
```
