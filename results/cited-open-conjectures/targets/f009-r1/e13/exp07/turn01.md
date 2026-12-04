```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import reduce
from math import gcd
import numpy as np

p = 5
rev = [0, 4, 3, 2, 1]
seeds = [(1,0,0,0,0), (1,1,0,0,0), (1,0,1,0,0),
         (2,1,0,0,0), (2,0,1,0,0), (3,1,0,0,0), (3,0,1,0,0)]

def layer(mask):
    V = {(0,)*5, (1,)*5}
    for i, v in enumerate(seeds):
        if mask >> i & 1:
            V.update(v[j:]+v[:j] for j in range(p))
    return np.array(sorted(V), dtype=np.int64)

def facets3(Y):
    U = np.unique(Y, axis=0)
    T = np.array(list(combinations(range(len(U)), 3)))
    v = U[T[:,0]]
    n = np.cross(U[T[:,1]]-v, U[T[:,2]]-v)
    nz = np.any(n != 0, axis=1)
    n, v = n[nz], v[nz]
    n //= np.gcd.reduce(abs(n), axis=1)[:,None]
    b = (n*v).sum(axis=1)
    gap = n @ U.T - b[:,None]
    hi, lo = gap.max(axis=1)==0, gap.min(axis=1)==0
    assert not (hi & lo).any()
    return np.unique(np.vstack((np.c_[n[hi], b[hi]], -np.c_[n[lo], b[lo]])), axis=0)

def bits(flags):
    return sum(1 << int(j) for j in np.flatnonzero(flags))

def screen(mask):
    V = layer(mask)
    Y = (V + V[:,rev])[:,:3]
    F = facets3(Y)
    n, b = F[:,:3], F[:,3]
    I = [bits(row) for row in (n @ Y.T == b[:,None])]
    G = 2*np.array(list(product(*(range(int(x)//2+1) for x in Y.max(axis=0)))))
    G = G[(G @ n.T <= b).all(axis=1)]
    W = [bits(row) for row in (n @ G.T == b[:,None])]
    full = (1 << len(V))-1
    faces = {full: ((1 << len(G))-1, ())}
    for i,(fi,wi) in enumerate(zip(I,W)):
        for f,(w,inds) in list(faces.items()):
            q = f & fi
            if q and q not in faces:
                faces[q] = (w & wi, inds+(i,))
    # Each nonempty exposed top set lifts together with its reflected bottom set.
    # This lift is an edge exactly when the top set is a singleton.
    bad = [(f,inds) for f,(w,inds) in faces.items() if f.bit_count()>1 and w==0]
    detail = None
    if bad:
        f,inds = min(bad, key=lambda a:(a[0].bit_count(),len(a[1]),a[0]))
        N = n[list(inds)].sum(axis=0)
        N //= reduce(gcd, map(abs,map(int,N)))
        detail = (tuple(map(int,N)), tuple(map(tuple,V[[j for j in range(len(V)) if f>>j&1]].tolist())))
    return len(bad), sum(f.bit_count()>1 for f in faces), detail, F

survive, hist, sample = [], Counter(), {}
for mask in range(1,128):
    nb, nf, obstruction, F = screen(mask)
    k = (mask>>3).bit_count()
    hist[k, bool(nb)] += 1
    if not nb:
        survive.append(mask)
    elif k not in sample:
        sample[k] = (mask,nb,nf,obstruction)
print("bits 0..6 =", seeds)
print("reflection pass/fail by number of heavy orbits:",
      [(k,hist[k,False],hist[k,True]) for k in range(5)])
print("passing masks:",survive)
print("first failures: heavy count -> (mask, bad faces, required reflection faces, (normal on doubled projection, exposed top set))")
for k,ex in sorted(sample.items()):
    print(k,ex)
print("The rotation-fixed projection is [0,1] times [-H,H]: coordinate sums of every nonconstant seed are strictly between 0 and 5. Its four corners lift to constant columns. Thus every rotation-stable face, including any with full dihedral stabilizer, has a rotation witness; a full-stabilizer face has a constant-column witness at z=0.")
```
