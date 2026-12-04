```python
import itertools as it
import math
import os
import pickle
import tempfile
from collections import Counter
import numpy as np

# Cell 4*j+i: columns +3,-3,+4,-4,+5,-5; rows +1,-1,+2,-2.
# Row symmetry fixes the capacity-5 cell at 16 without loss.
base = (0, 1, 2, 3, 8, 9, 10, 11, 16)
light = tuple(i for i in range(24) if i not in base)
A = np.zeros((6,24), dtype=np.int16)
for h in range(24):
    j,i = divmod(h,4)
    A[0,h] = 1
    A[1+i//2,h] = 1-2*(i%2)
    A[3+j//2,h] = 1-2*(j%2)

def kernel(cells):
    B = A[:,cells].copy() % 3
    piv = []
    for j in range(len(cells)):
        d = len(piv)
        nz = np.flatnonzero(B[d:,j])
        if len(nz):
            h = d+int(nz[0])
            B[[d,h]] = B[[h,d]]
            B[d] = B[d]*B[d,j] % 3
            f = B[:,j].copy()
            f[d] = 0
            B = (B - f[:,None]*B[d]) % 3
            piv.append(j)
    free = sorted(set(range(len(cells)))-set(piv))
    K = np.zeros((len(free),len(cells)), dtype=np.int16)
    K[:,free] = np.eye(len(free), dtype=np.int16)
    K[:,piv] = -B[:len(piv),free].T % 3
    assert not np.any((K @ A[:,cells].T) % 3)
    return K

digits = {}
def vec(d):
    if d not in digits:
        digits[d] = ((np.arange(3**d)[:,None] //
                      (3**np.arange(d))[None,:]) % 3).astype(np.int16)
    return digits[d]

# Since every positive capacity is 2 mod 3, the bounds on z in y=r+3z
# are independent of r: 0..2 on eight cells, 0..1 on one, zero elsewhere.
z8 = vec(8)
z = np.column_stack((np.tile(z8,(2,1)),np.repeat([0,1],len(z8))))
zm = z @ A[:,base].T
p5 = 3**np.arange(5)
lifts = np.zeros((18,243), dtype=bool)
lifts[zm[:,0], (zm[:,1:] % 3) @ p5] = True
rng = np.random.default_rng(90719)

def retained(cells,K):
    d = len(K)
    V = vec(d)
    R = (V @ K) % 3
    m = R @ A[:,cells].T
    assert not np.any(m % 3)
    s = (45-m[:,0])//3
    valid = (s>=0)&(s<=17)&lifts[s.clip(0,17),((-m[:,1:]//3)%3)@p5]
    assert not valid[0]   # No 45-hit made only of triples in this profile.
    ix = np.flatnonzero(valid)
    neg = ((-V[ix])%3) @ (3**np.arange(d))
    ix = np.unique(np.minimum(ix,neg))
    rng.shuffle(ix)
    return V[ix]

# Maps K -> F_3^2 up to target GL(2,3). Tags are encoded a+3*b.
# The first nonzero image is 1 and the first independent image is 3.
def extend(M):
    lim = np.where(np.any(M>=3,axis=1),9,
                   np.where(np.any(M!=0,axis=1),4,2))
    i,t = np.where(np.arange(9)[None,:]<lim[:,None])
    return np.column_stack((M[i],t.astype(np.int16)))

def filter_maps(M,R):
    for start in range(0,len(R),24):
        U = R[start:start+24].T
        zero = (((M%3) @ U)%3==0) & (((M//3) @ U)%3==0)
        M = M[~np.any(zero,axis=1)]
        if not len(M):
            break
    return M

M = np.empty((1,0),dtype=np.int16)
K = kernel(base)
for _ in range(len(K)):
    M = extend(M)
R = retained(base,K)
before = len(M)
M = filter_maps(M,R)
print("8 full + 5 alone: kernel dim, retained projective points, maps before/after:",
      len(K),len(R),before,len(M),flush=True)

def mask(xs):
    return sum(1<<int(i) for i in xs)

profiles = np.array([mask(xs) for xs in it.combinations(range(15),10)],
                    dtype=np.int32)
blocks = [] if len(M) else [0]
prev = {():M} if len(M) else {}
for size in range(1,5):
    curr = {}
    newblocks = []
    stats = Counter()
    for xs in it.combinations(range(15),size):
        if any(xs[:i]+xs[i+1:] not in prev for i in range(size)):
            stats["excluded_by_subset"] += 1
            continue
        cells = base+tuple(light[i] for i in xs)
        K = kernel(cells)
        tags = prev[xs[:-1]]
        if tags.shape[1]<len(K):
            tags = extend(tags)
        assert tags.shape[1]==len(K)
        R = retained(cells,K)
        tags = filter_maps(tags,R)
        if len(tags):
            curr[xs] = tags
            stats["surviving_partial_profiles"] += 1
            stats["surviving_map_classes"] += len(tags)
        else:
            newblocks.append(mask(xs))
    blocks.extend(newblocks)
    for b in newblocks:
        profiles = profiles[(profiles&b)!=b]
    prev = curr
    print("added lights",size,dict(stats),"minimal blockers",len(newblocks),
          "unexcluded 10-light choices (fixed 5)",len(profiles),flush=True)
    if not len(profiles):
        break
print("unexcluded labelled 19-cell profiles:",4*len(profiles),"of",4*math.comb(15,10))
if len(profiles):
    fd,name = tempfile.mkstemp(prefix="egz19_",suffix=".pkl",dir=".")
    with os.fdopen(fd,"wb") as f:
        pickle.dump((size,prev,blocks,profiles,base,light),f)
    print("continuation file:",name)
```
