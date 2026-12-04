```python
from itertools import product
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

# Reconstruct the shortlist allowing either unlisted row to be full or empty.
# The same B is tested just once, not again under a separate "rows of D" convention.
L = 127
def rot(x, j):
    return ((x << j) | (x >> (7-j))) & L

aff = [[sum(1 << ((u*i+v) % 7) for i in range(7) if x >> i & 1)
        for x in range(128)] for u in range(1,7) for v in range(7)]
def vertical(r):
    return [tuple(r[(s+e*i) % 4] for i in range(4))
            for s in range(4) for e in (1,-1)]

def canon(r):
    return min(t for f in aff for t in vertical(tuple(f[x] for x in r)))

# First quotient by horizontal affine maps, keeping the partial rows ORDERED.
seen, pairs = set(), []
for a,b in product(range(1,127), repeat=2):
    if (a,b) not in seen:
        pairs.append((a,b))
        seen.update((f[a],f[b]) for f in aff)
singles = sorted({min(f[x] for f in aff) for x in range(1,127)})
reps = set()
for r in product((0,L), repeat=4):
    reps.add(canon(r))
for a in singles:
    for tail in product((0,L), repeat=3):
        reps.add(canon((a,)+tail))
for a,b in pairs:
    for p,q in product((0,L), repeat=2):
        reps.add(canon((a,b,p,q)))
        reps.add(canon((a,p,b,q)))

def mask(r):
    return sum(x << (7*y) for y,x in enumerate(r))

def gains(r):
    B = mask(r)
    sat = [mask(tuple(rot(x,j) for x in r)) for j in range(7)]
    unions = [0]*128
    for z in range(1,128):
        b = z & -z
        unions[z] = unions[z-b] | sat[b.bit_length()-1]
    result = []
    for s in range(4):
        # Move the pivot back rather than moving all satellites forward.
        pivot = mask(tuple(r[(i+s)%4] for i in range(4)))
        w = np.array([1 << (28-(p|v).bit_count()) for p in (0,pivot)
                      for v in unions], dtype=np.int64)
        for i in range(8):
            h = 1 << i
            v = w.reshape(-1,2*h)
            v[:,:h] -= v[:,h:]
        assert w.min() >= 0 and w[128:].sum() == 1 << (28-B.bit_count())
        I = np.flatnonzero(w[128:])
        O = np.array([t for t in range(128) if t.bit_count() >= 3 and w[t]],dtype=int)
        profit = int(w[O].sum())
        # Every nonempty choice pays at least the no-satellite pivot class.
        if profit <= w[128]:
            result.append(0)
            continue
        j,k = np.nonzero((O[:,None] & I[None,:]) == 0)
        rows = np.r_[np.full(len(O),256),O[j],128+I]
        cols = np.r_[O,128+I[k],np.full(len(I),257)]
        cap = np.r_[w[O],np.full(len(j),profit+1),w[128+I]]
        g = coo_matrix((cap,(rows,cols)),shape=(258,258)).tocsr()
        result.append(profit-int(maximum_flow(g,256,257).flow_value))
    return tuple(result)

hits = []
for r in sorted(reps):
    g = gains(r)
    if max(g):
        hits.append((max(g),r,g))
print("orbits tested by number of partial rows",
      sorted(Counter(sum(x not in (0,L) for x in r) for r in reps).items()))
print("positive orbits",len(hits))
for _,r,g in sorted(hits,reverse=True):
    print("B row masks",r,"star",1 << (28-mask(r).bit_count()),"relaxed gains",g)
```
