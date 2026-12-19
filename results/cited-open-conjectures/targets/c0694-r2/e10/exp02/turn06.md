```python
import itertools as it
import math
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix

# Exhaust the two interacting radius-two neighborhoods of the fixed
# noncenters (13 14 15) and (13 15 14), without extra symmetry on E.
U = np.uint64
T = list(it.combinations(range(16), 2))
P = np.array([1 << (4*i) for i in range(16)], dtype=U)
I = U(sum(i << (4*i) for i in range(16)))

def table(g):
    return np.array([[(g[v & 15] << (4*g[2*j])) |
                      (g[v >> 4] << (4*g[2*j+1])) for v in range(256)]
                     for j in range(8)], dtype=U)

def rel(x, lut):
    b = np.ascontiguousarray(x, dtype=U).view(np.uint8).reshape(-1, 8)
    z = np.zeros(len(b), dtype=U)
    for j in range(8):
        z |= lut[j, b[:,j]]
    return z

H = [table([(j+k)%13 if j < 13 else j for j in range(16)]) for k in range(13)]
G = table([(2*j)%13 for j in range(13)] + [13,14,15])

def canon(x):
    z = np.array(x, dtype=U, ndmin=1).copy()
    for lut in H[1:]:
        np.minimum(z, rel(x, lut), out=z)
    return z

def swap(x, i, j):
    d = ((x >> (4*i)) ^ (x >> (4*j))) & U(15)
    return x ^ (d << (4*i)) ^ (d << (4*j))

def ell(x):
    x = int(x)
    seen = 0
    d = 16
    for i in range(16):
        if not (seen >> i) & 1:
            d -= 1
            while not (seen >> i) & 1:
                seen |= 1 << i
                i = (x >> (4*i)) & 15
    return d

def side(tail):
    root = np.array([tuple(range(13)) + tail],dtype=U) @ P
    odd = np.unique(canon(np.concatenate([swap(root,i,j) for i,j in T])))
    rows = odd[[ell(x)==3 for x in odd]]
    assert len(rows)==9 and len(odd)==12
    cand = np.unique(canon(np.concatenate([swap(rows,i,j) for i,j in T])))
    cand = cand[[ell(x)==4 for x in cand]]
    stars = np.sort(np.stack([canon(swap(cand,i,j)) for i,j in T],axis=1),axis=1)
    safe = np.all(stars[:,1:] != stars[:,:-1],axis=1)
    cand,stars = cand[safe],stars[safe]
    masks = sum((np.any(stars==r,axis=1).astype(np.int32)<<k) for k,r in enumerate(rows))
    ar = np.array([int(x).bit_count() for x in masks])
    assert np.all((ar==2)|(ar==3))
    return rows,cand,stars,masks,ar

ra,ca,sa,ma,aa = side((14,15,13))
rb,cb,sb,mb,ab = side((15,13,14))
assert not np.intersect1d(ra,rb).size and not np.intersect1d(ca,cb).size
allstars = np.vstack((sa,sb))
words, ids = np.unique(allstars,return_inverse=True)
inc = csr_matrix((np.ones(allstars.size,np.int32),
                  (np.repeat(np.arange(len(allstars)),120),ids.ravel())),
                 shape=(len(allstars),len(words)))
clash = (inc @ inc.T).toarray() != 0
na = len(ca)
print("root rows:",[[f"{int(x):016x}" for x in rs] for rs in (ra,rb)],flush=True)
print("safe candidate orbit counts by number of root rows:",
      sorted(Counter(aa.tolist()).items()),sorted(Counter(ab.tolist()).items()),flush=True)

# The nine free row orbits split into either 3+3+3 or 3+2+2+2.
# Enumerate mask partitions first, then all actual center-orbit choices.
def exact_local(masks, collision):
    groups = {int(m):np.flatnonzero(masks==m) for m in np.unique(masks)}
    def partitions(left):
        if not left:
            yield ()
        else:
            bit = left & -left
            for m in groups:
                if m&bit and m&left==m:
                    for rem in partitions(left^m):
                        yield (m,)+rem
    out = {}
    for part in partitions(511):
        # Put the unique triangle first in the 4-column case.
        part = sorted(part,key=lambda m:(-m.bit_count(),m))
        choices = np.array(np.meshgrid(*(groups[m] for m in part),
                                        indexing="ij"),dtype=np.int32).reshape(len(part),-1).T
        good = np.ones(len(choices),bool)
        for i,j in it.combinations(range(len(part)),2):
            good &= ~collision[choices[:,i],choices[:,j]]
        if good.any():
            out.setdefault(len(part),[]).append(choices[good])
    return {k:np.concatenate(v) for k,v in out.items()}

pa = exact_local(ma,clash[:na,:na])
pb = exact_local(mb,clash[na:,na:])
print("exhaustive one-root stars by number of selected orbits:",
      {k:len(v) for k,v in pa.items()},{k:len(v) for k,v in pb.items()},flush=True)
assert set(pa)==set(pb)=={4}
A,B = pa[4],pb[4]
assert np.all(aa[A[:,0]]==3) and np.all(ab[B[:,0]]==3)

# Count compatible ordered pairs. Multipliers merely identify equivalent
# counting queries: individual selected stars need not be multiplier-invariant.
ga = np.searchsorted(ca,canon(rel(ca,G)))
assert np.array_equal(ca[ga],canon(rel(ca,G)))
tri = sorted(set(map(int,A[:,0])))
rep, mult = {},{}
for t in tri:
    orbit = {t}
    q = int(ga[t])
    while q not in orbit:
        orbit.add(q); q = int(ga[q])
    assert q==t
    rep[t] = min(orbit)
    mult[t] = len(orbit)
use = A[np.array([rep[int(t)]==int(t) for t in A[:,0]])]
cross = clash[:na,na:]
blocked = []
for c in range(na):
    v = np.any(cross[c,B],axis=1)
    blocked.append(int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little"))
total = 0
extensions = Counter()
witness = None
for t,b,c,d in use:
    excluded = blocked[t] | blocked[b] | blocked[c] | blocked[d]
    n = len(B)-excluded.bit_count()
    total += mult[int(t)]*n
    extensions[n] += mult[int(t)]
    if n and witness is None:
        z = (~excluded) & ((1<<len(B))-1)
        j = (z & -z).bit_length()-1
        witness = np.r_[ca[[t,b,c,d]],cb[B[j]]]
assert sum(extensions.values())==len(A)
print("ordered compatible two-root assignments:",total,"of",len(A)*len(B),
      "extensions per first star min/max:",min(extensions),max(extensions),
      "first stars with no extension:",extensions[0],flush=True)

if witness is not None:
    centers = np.unique(np.concatenate([rel(witness,lut) for lut in H]))
    pins = np.array([sum(((j+k)%13 if j<13 else j) << (4*j) for j in range(16))
                     for k in range(13)],dtype=U)
    centers = np.r_[pins,centers]
    products = np.concatenate([swap(centers,i,j) for i,j in T])
    assert len(np.unique(products))==len(products)==120*(13+8*13)
    for tail in ((14,15,13),(15,13,14)):
        root = np.array([tuple(range(13))+tail],dtype=U) @ P
        target = np.concatenate([swap(root,i,j) for i,j in T])
        assert np.isin(target,products).all()
    print("sample eight length-four representatives, little-nibble image encoding:",
          [f"{int(x):016x}" for x in witness])
    print("verified with all thirteen forced pins:",len(centers),
          "actual centers,",len(products),"distinct actual odd products")
```
