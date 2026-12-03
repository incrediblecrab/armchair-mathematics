```python
import itertools, math
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
import numpy as np

# Search every six-input cubic with nonzero singletons, including every
# binary re-encoding of a sparse gate that has these properties. Each
# singleton is in (1/4)Z, and after input flips their sum is at most
# E|X1+...+X6| = 15/8. Thus the sorted magnitudes times four are
# (1,1,1,1,1,b) with b = 1 or 2. No cubic bound from the log is needed here.
def inds(n, d):
    return [s for s in range(1 << n) if s.bit_count() == d]

single4, pair4, triple4 = [inds(4,d) for d in (1,2,3)]
single5 = inds(5,1)
x = np.arange(16, dtype=np.uint32)
bits = ((np.arange(65536,dtype=np.uint32)[:,None] >> x) & 1).astype(np.int8)
H = np.array([[(-1)**((i&j).bit_count()) for i in range(16)] for j in range(16)],
             dtype=np.int8)
W = (1-2*bits) @ H
W = W[W[:,-1] == 0]
parts = defaultdict(list)
for i,t in enumerate(W[:,triple4]):
    parts[t.tobytes()].append(i)
print("four-input cubic slices:",len(W),"triple classes:",len(parts),
      "five-input cubics:",sum(len(g)**2 for g in parts.values()),flush=True)

def packed(a):
    a = np.ascontiguousarray(a)
    return a.view(np.dtype((np.void,a.shape[1]*a.itemsize))).reshape(-1)

@lru_cache(None)
def check(support,b):
    masks = [s for s in range(64) if (support >> s) & 1]
    maximal = [s for s in masks if not any(t != s and s&t == s for t in masks)]
    rows = np.array([[(s>>i)&1 for i in range(6)] for s in maximal],dtype=np.int64)
    q = rows.sum(axis=0)
    a = (1,1,1,1,1,b)
    N = len(rows)
    for k in range(129):
        assert min(q) >= 1
        e = sum(Fraction(N*v*v,16*int(u)) for u,v in zip(q,a))
        if e <= 1:
            return k,e
        q += rows[np.argmax(rows @ ((np.asarray(a)/q)**2))]
        N += 1
    return -1,e

counts = Counter()
worst = Fraction(0)
worst_data = None
fail = set()
for g in parts.values():
    V = W[g]
    # Two four-bit slices assemble to a five-bit cubic exactly when their
    # cubic parts agree. All four slices of a six-bit cubic belong to g.
    lo = (V[:,None,:]+V[None,:,:]).reshape(-1,16)
    hi = (V[:,None,:]-V[None,:,:]).reshape(-1,16)
    A = np.column_stack((lo,hi))
    # The five-bit cubic coefficients not containing the fifth coordinate
    # are already fixed by g; the remaining six are hi[:,pair4].
    T = hi[:,pair4]
    U = A[:,single5]
    key = packed(np.column_stack((T,A[:,0],U)))
    order = np.argsort(key)
    keys = key[order]
    # Permuting the first five inputs preserves the target singleton vector.
    rep = np.flatnonzero((U[:,:-1] <= U[:,1:]).all(axis=1))
    for b in (1,2):
        need = packed(np.column_stack((T[rep], A[rep,0]-16*b, 16-U[rep])))
        left,right = [np.searchsorted(keys,need,side=side) for side in ('left','right')]
        for j in np.flatnonzero(left < right):
            P = A[rep[j]]
            Q = A[order[left[j]:right[j]]]
            S = np.column_stack((P+Q,P-Q))
            assert (S[:,inds(6,1)] == np.array([16]*5+[16*b])).all()
            assert not S[:,[s for s in range(64) if s.bit_count()>3]].any()
            ms = np.packbits(S != 0,axis=1,bitorder="little").copy().view('<u8').ravel()
            counts["representatives",b] += len(ms)
            for m in np.unique(ms):
                k,e = check(int(m),b)
                if k < 0:
                    fail.add((int(m),b))
                else:
                    counts["max extra masks"] = max(k,counts["max extra masks"])
                    if e > worst:
                        worst,worst_data = e,(hex(int(m)),b,k)
print(dict(counts),"distinct support/objective pairs",check.cache_info().currsize,
      "largest certified energy",worst,worst_data,
      "unresolved",len(fail),sorted(fail)[:4])
```
