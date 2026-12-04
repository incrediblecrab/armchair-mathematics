```python
import os, numpy as np
from itertools import combinations
from collections import Counter
work = "/tmp/egz85-cf2zycf1"
z = np.load(os.path.join(work,"cores.npz"))
cores,ranks,A = (z[k] for k in ("cores","ranks","A"))
p3 = 3**np.arange(5)
v = np.arange(243)[:,None] // p3 % 3
add = (((v[:,None,:]+v[None,:,:])%3) @ p3).astype(np.uint8)
neg = ((-v%3) @ p3).astype(np.uint8)
minus = neg[add]
def packing(seq):
    masks = []
    for i,j,k in combinations(range(len(seq)),3):
        if minus[seq[i],seq[j]] == seq[k]:
            m = (1<<i)|(1<<j)|(1<<k)
            if any(not (m & b) for b in masks):
                return 2
            masks.append(m)
    return int(bool(masks))

stats = Counter()
profiles = []
for ci,(c,r,a) in enumerate(zip(cores,ranks,A)):
    if a[3,0]:
        continue
    r = int(r)
    pack = packing(np.repeat(c,2))
    h = np.flatnonzero(~a[2,neg])
    pair = ~a[1,minus]
    end = ~a[0,minus]
    # Normalize each first point outside the current span to the next unit vector.
    # A lexicographically minimal sorted triple under the pointwise stabilizer
    # of the core obeys these bounds; keeping ties can only duplicate tests.
    local = []
    n = 0
    for x in h[h<=3**r]:
        r1 = r+int(x==3**r)
        yy = h[(x<=h)&(h<=3**r1)&pair[x,h]]
        if not len(yy): continue
        r2 = r1+(yy==3**r1)
        valid = ((yy[:,None]<=h)&(h<=np.power(3,r2)[:,None])&
                 pair[x,h]&pair[yy[:,None],h]&end[add[x,yy,None] if False else add[x,yy][:,None],h])
        iy,iz = np.nonzero(valid)
        n += len(iy)
        if pack<2 and len(iy):
            local.append(np.column_stack((np.full(len(iy),ci),np.full(len(iy),x),yy[iy],h[iz])).astype(np.int16))
    stats[(r,pack,"tested cores")] += 1
    stats[(r,pack,"15-free cores")] += int(n>0)
    stats[(r,pack,"15-free extensions")] += n
    profiles.extend(local)
ext = np.concatenate(profiles) if profiles else np.empty((0,4),np.int16)
np.save(os.path.join(work,"ext.npy"),ext)
for r in range(6):
    for p in range(3):
        if stats[r,p,"tested cores"]:
            print("rank, core packing, tested cores, extendible cores, normalized extensions:",
                  r,p,*(stats[r,p,k] for k in ("tested cores","15-free cores","15-free extensions")))
print("15-free extensions needing final packing test:",len(ext))
```

