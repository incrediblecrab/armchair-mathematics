```python
from array import array
from functools import lru_cache
from math import comb
import numpy as np
import sympy as sp

R = 511
def rot(d,j):
    return ((d << j) | (d >> (9-j))) & R

supports = [1 << j for j in range(9)] + [rot(p,j) for p in (11,13) for j in range(9)]
E = (1 << 27)-1
inside = [sum(1 << i for i,p in enumerate(supports) if p & ~d == 0) for d in range(512)]
canon = [min(rot(d,j) for j in range(9)) for d in range(512)]
free = [sum(1 << m for m in range(512) if not m & (1 << j)) for j in range(9)]
steps = [[(free[j],1 << j) for j in range(9) if p & (1 << j)] for p in supports]

@lru_cache(32768)
def forced(M):
    return inside[sum(1 << j for j in range(9) if not M & free[j])]

flats, types = array('I'), array('H')
ids, reps, ranks = {}, [], []
def record(F,k):
    d = F & R
    q = k-d.bit_count()
    assert inside[d] & ~F == 0 and (F & ~inside[d]).bit_count() == q
    key = canon[d],q
    if key not in ids:
        ids[key] = len(reps)
        reps.append(F)
        ranks.append(k)
    flats.append(F)
    types.append(ids[key])

# M encodes all row sets onto which the current basis can be matched.
# An element outside the basis is in its closure iff all its rows are forced.
def walk(B,F,M,k,first):
    record(F,k)
    if k == 8:
        return
    todo = (E ^ F) & -(1 << first)
    while todo:
        b = todo & -todo
        todo -= b
        e = b.bit_length()-1
        N = 0
        for mask,shift in steps[e]:
            N |= (M & mask) << shift
        assert N
        T = B | b | forced(N)
        if not (T & ~F & (b-1)):
            walk(B|b,T,N,k+1,e+1)

walk(0,0,1,0,0)
record(E,9)
A, I = np.frombuffer(flats,np.uint32), np.frombuffer(types,np.uint16)
assert len(np.unique(A)) == len(A)
counts = np.bincount(np.array(ranks)[I],minlength=10).tolist()
print("distinct labelled flats",len(A),"rank counts",counts,flush=True)
assert counts == [1,27,351,2871,16290,66969,202440,440640,591111,1]

# Actual labelled containment, grouping only isomorphic lower restrictions.
flags = {}
for i in sorted(range(len(reps)),key=ranks.__getitem__):
    n = ranks[i]
    f = [1]+[0]*((1 << max(n-1,0))-1)
    below = np.bincount(I[(A & np.uint32(E ^ reps[i])) == 0],minlength=len(reps))
    for j in np.flatnonzero(below):
        k = ranks[j]
        if 0 < k < n:
            for m,a in enumerate(flags[j]):
                f[(1 << (k-1)) | m] += int(below[j])*a
    flags[i] = f

h = flags[ids[R,0]].copy()
print("maximal chains",h[-1],"restriction types",len(reps))
for j in range(8):
    for m in range(256):
        if m & (1 << j):
            h[m] -= h[m ^ (1 << j)]
G = [0]*5
for m in range(128):
    if not m & (m << 1):
        G[m.bit_count()] += h[255 ^ m]
H = [sum(a*comb(8-2*j,k-j) for j,a in enumerate(G) if j <= k <= 8-j)
     for k in range(9)]
print("Theorem 4.9: G",G,"H*",H)
assert G == [618364,158341667,2468728320,5292248912,934170172]
p = sp.Poly.from_list(H[::-1],sp.Symbol('x'))
factors = p.sqf_list()[1]
print("square-free degrees/multiplicities",[(q.degree(),m) for q,m in factors],
      "negative roots with multiplicity",sum(m*q.count_roots(-sp.oo,0) for q,m in factors))
```
