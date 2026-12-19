```python
from collections import Counter
from itertools import product
from math import comb
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

# The log does not give the fourteen masks. Test whether "two-row" means
# two distinct row patterns, possibly repeated, rather than two occupied rows.
# The earlier scan already exhausted targets with at most two partial rows.
L = 127
def rot(x, j):
    return ((x << j) | (x >> (7-j))) & L

aff = [[sum(1 << ((u*i+v) % 7) for i in range(7) if a >> i & 1)
        for a in range(128)] for u in range(1,7) for v in range(7)]
vert = sorted({tuple((s+e*i) % 4 for i in range(4))
               for s in range(4) for e in (-1,1)})

def vertical_min(r):
    return min((r[i],r[j],r[k],r[l]) for i,j,k,l in vert)

seen, pairs = set(), []
for a in range(1,127):
    for b in range(a,127):
        if (a,b) not in seen:
            pairs.append((a,b))
            seen.update(tuple(sorted((f[a],f[b]))) for f in aff)

patterns = sorted({vertical_min(r) for r in product(range(4),repeat=4)
                   if sum(x >= 2 for x in r) >= 3})
reps = set()
for a,b in pairs:
    images = sorted({(f[a],f[b]) for f in aff})
    for q in patterns:
        if a != b and (2 not in q or 3 not in q):
            continue
        if a == b and 3 in q:
            continue
        reps.add(min(vertical_min(tuple((0,L,x,y)[i] for i in q))
                     for x,y in images))

# block[a,b,z] counts required positions in a row when the satellites
# indexed by z require shifts of a, and the pivot additionally requires b.
pop = np.array([i.bit_count() for i in range(128)],dtype=np.uint8)
un = np.zeros((128,128),dtype=np.uint8)
for z in range(1,128):
    bit = z & -z
    j = bit.bit_length()-1
    un[:,z] = un[:,z-bit] | np.array([rot(a,j) for a in range(128)],dtype=np.uint8)
block = pop[un[:,None,:] | np.arange(128,dtype=np.uint8)[None,:,None]]
powers = np.array([1 << (28-i) for i in range(29)],dtype=np.int64)
def invert(v):
    w = v.copy()
    for i in range(7):
        h = 1 << i
        t = w.reshape(-1,2*h)
        t[:,:h] -= t[:,h:]
    return w

def gains(r):
    allw = invert(powers[sum(block[a,0] for a in r)])
    assert allw.min() >= 0 and allw.sum() == 1 << 28
    star = 1 << (28-sum(a.bit_count() for a in r))
    ans = []
    for s in range(4):
        iw = invert(powers[sum(block[a,r[(i+s)%4]] for i,a in enumerate(r))])
        ow = allw-iw
        assert iw.min() >= 0 and ow.min() >= 0 and iw.sum() == star
        O = np.flatnonzero((pop>=3) & (ow>0))
        profit = int(ow[O].sum())
        # Every nonempty choice must pay for all pivot members whose
        # satellite bits occur in no eligible outside class.
        union = int(np.bitwise_or.reduce(O,initial=0))
        I = np.flatnonzero(iw)
        if profit <= int(iw[I[(I & union)==0]].sum()):
            ans.append(0)
            continue
        j,k = np.nonzero((O[:,None] & I[None,:])==0)
        edges = (np.r_[np.full(len(O),256),O[j],128+I],
                 np.r_[O,128+I[k],np.full(len(I),257)])
        cap = np.r_[ow[O],np.full(len(j),profit+1),iw[I]]
        g = coo_matrix((cap,edges),shape=(258,258)).tocsr()
        ans.append(profit-int(maximum_flow(g,256,257).flow_value))
    return tuple(ans)

assert gains((0,0,1,127)) == (0,573440,568960,564480)
hits = []
for r in sorted(reps):
    g = gains(r)
    if max(g):
        hits.append((max(g),r,g))
print("additional orbits by number of partial rows",
      sorted(Counter(sum(x not in (0,L) for x in r) for r in reps).items()))
print("additional positive orbits",len(hits),"combined with earlier ten",10+len(hits))
for _,r,g in sorted(hits,reverse=True):
    print("B row masks",r,"star",1 << (28-sum(x.bit_count() for x in r)),
          "three-of-seven gains",g)
```
