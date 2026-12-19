```python
from itertools import combinations, permutations
from collections import Counter
import os, tempfile
import numpy as np

I = np.arange(32, dtype=np.uint8)
bits = ((I[:, None] >> np.arange(5)) & 1).astype(np.uint8)
weights = 1 << np.arange(5)
pc = bits.sum(axis=1).astype(np.int16)
# z has low bits p and high bits t, one of each per long coordinate.
s = pc[:, None] + 2*pc[None, :]
r = s + 4*pc[31 ^ (I[:, None] | I[None, :])]
# F(0,4z)={4s,4r-1}; F(2,4z)={2+4s,1+4(r-1)}.
perm = (bits[:, list(permutations(range(5)))] @ weights).astype(np.uint8).T
seen = set()
reps = []
for cols in combinations(range(1,32),5):
    if cols in seen:
        continue
    orbit = set(map(tuple, np.sort(perm[:,cols], axis=1).tolist()))
    seen.update(orbit)
    image = np.zeros(32, dtype=np.uint8)
    for j,k in enumerate(cols):
        image ^= bits[:,j]*k
    if len(set(image.tolist())) == 32:
        reps.append((cols, len(orbit)))
assert sum(m for _,m in reps) == 83328
print("binary basis orbits", len(reps), flush=True)

surv = []
counts = Counter()
hist = Counter()
for cols, mult in reps:
    bp = bits @ bits[list(cols)]
    q = ((bp & 1) @ weights).astype(np.uint8)
    carry = (((bp >> 1) & 1) @ weights).astype(np.uint8)
    # Destination high bits for each (p,h,t), where h=Hp.
    high = carry[:,None,None] ^ I[None,:,None] ^ q[None,None,:]
    ys, yr = s[q[:,None,None], high], r[q[:,None,None], high]
    xs, xr = s[:,None,:], r[:,None,:]
    good0 = ~((xs == yr) | (xr == ys)).any(axis=2)
    good2 = ~((xs == yr-1) | (xr-1 == ys)).any(axis=2)
    if not good0[0,0] or not good0.any(axis=1).all():
        continue
    counts["basis passing independent a=0 domains"] += mult
    good0[0,1:] = False  # H0=0
    # E[c,p,h] means h=Hp escapes all t at a=0,2, with c the low bits of c_short.
    E = good0[None,:,:] & good2[:,I[:,None]^I[None,:]].transpose(1,0,2)
    cs = np.flatnonzero(E.any(axis=2).all(axis=1))
    if len(cs):
        counts["basis passing independent a=0,2 domains for some c"] += mult
        counts["(basis,c) passing"] += mult*len(cs)
        hist[len(cs)] += mult
        for c in cs:
            surv.append((*cols,mult,int(c)))
print(dict(counts))
print("number of viable c : labeled-by-sorted-columns basis count", sorted(hist.items()))
with tempfile.NamedTemporaryFile(prefix="egz80-even-",suffix=".npz",delete=False) as f:
    np.savez_compressed(f, reps=np.array([(*k,m) for k,m in reps],dtype=np.int16),
                        surv=np.asarray(surv,dtype=np.int16).reshape(-1,7))
    print("orbit/c records",len(surv),"checkpoint",f.name)
```
