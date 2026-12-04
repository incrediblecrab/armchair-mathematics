```python
import itertools as it
import math
import os
import pickle
import tempfile
from collections import Counter
import numpy as np

# Columns 0,...,5 are +e3,-e3,+e4,-e4,+e5,-e5.
# Each column is a four-bit mask, rows +e1,-e1,+e2,-e2.
groups = [(a, b) for a in range(16) for b in range(a, 16)]
rowperms = [p for p in it.permutations(range(4))
            if (p[0] ^ p[1]) == 1 and (p[2] ^ p[3]) == 1]
maps = [[sum(((a >> i) & 1) << p[i] for i in range(4))
         for a in range(16)] for p in rowperms]
A = np.zeros((6, 24), dtype=np.int16)
for j in range(6):
    for i in range(4):
        h = 4*j+i
        A[0,h] = 1
        A[1+i//2,h] = (-1)**(i%2)
        A[3+j//2,h] = (-1)**(j%2)

def ker(B):
    B = B.copy() % 3
    d, piv = 0, []
    for j in range(B.shape[1]):
        q = np.flatnonzero(B[d:,j])
        if not len(q):
            continue
        v = d + int(q[0])
        B[[d,v]] = B[[v,d]]
        B[d] = B[d]*B[d,j] % 3
        f = B[:,j].copy()
        f[d] = 0
        B = (B - f[:,None]*B[d]) % 3
        piv.append(j)
        d += 1
    free = sorted(set(range(B.shape[1]))-set(piv))
    K = np.zeros((len(free), B.shape[1]), dtype=np.int16)
    K[:,free] = np.eye(len(free), dtype=np.int16)
    K[:,piv] = (-B[:d,free].T) % 3
    return K

digits = {}
def vectors(d):
    if d not in digits:
        digits[d] = ((np.arange(3**d)[:,None] //
                      (3**np.arange(d))[None,:]) % 3).astype(np.int16)
    return digits[d]

full = np.array([s for s in range(8192) if s.bit_count()==8], dtype=np.int32)
bits = 1 << np.arange(13, dtype=np.int32)
tot, missed, orbs = Counter(), Counter(), Counter()
survivors = []
for t in it.combinations_with_replacement(groups,3):
    cols = sum(t, ())
    if sum(c.bit_count() for c in cols) != 13:
        continue
    orbit = {tuple(sorted(tuple(sorted((m[a],m[b]))) for a,b in t))
             for m in maps}
    if t != min(orbit):
        continue
    w = len(orbit)*6*2**sum(a!=b for a,b in t)
    for n in Counter(t).values():
        w //= math.factorial(n)
    rows = 0
    for c in cols:
        rows |= c
    component = rows & -rows
    while True:
        old = component
        for c in cols:
            if c & component:
                component |= c
        if component == old:
            break
    kind = ('disconnected' if component!=rows else
            'spanning' if rows==15 and all(cols) else 'nonspanning')
    cells = [4*j+i for j,c in enumerate(cols) for i in range(4) if c>>i&1]
    K = ker(A[:,cells])
    Z = (vectors(len(K)) @ K) % 3
    Z = Z[Z.sum(axis=1)==15]
    # y=3z is a tag-independent 45-hit iff z has length 15,
    # Az=0 (mod 3), and its twice-used cells are all full.
    good = np.zeros(8192, dtype=bool)
    good[(Z==2).astype(np.int32) @ bits] = True
    for i in range(13):
        b = good.reshape(-1,2,1<<i)
        b[:,1,:] |= b[:,0,:]
    left = full[~good[full]]
    orbs[kind] += 1
    tot[kind] += w*len(full)
    missed[kind] += w*len(left)
    if len(left):
        survivors.append((tuple(cols), w, kind, left.tolist()))
assert sum(tot.values()) == math.comb(24,13)*math.comb(13,8)
print("support orbits:", dict(orbs))
print("labelled profiles:", dict(tot))
print("no r=0 witness:", dict(missed))
print("surviving support representatives and unweighted profiles:",
      len(survivors), sum(len(a[3]) for a in survivors))
print("largest survivor batches (number, columns, orbit weight, class):",
      sorted([(len(v),c,w,k) for c,w,k,v in survivors], reverse=True)[:8])
fd, name = tempfile.mkstemp(prefix="egz13_",suffix=".pkl",dir=".")
with os.fdopen(fd,"wb") as f:
    pickle.dump(survivors,f)
print("survivor file:", name)
```
