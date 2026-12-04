```python
from itertools import combinations
from math import comb
from collections import Counter
import numpy as np

def weights(H, w, overrides):
    return tuple(overrides.get(i, w if i in H else 1) for i in range(11))

even = (0, 2, 4, 6, 8)
cases = [
    (15, weights(even, 6, {0:5})),
    (15, weights((0,1,4,6,8), 6, {0:5})),
    (15, weights((2,3,6,7,10), 6, {10:5})),
    (18, weights((0,1,4,5,8), 7, {0:8,4:8})),
    (18, weights(even, 7, {0:8,4:8})),
    (18, weights(even, 7, {1:2,7:2})),
    (20, weights(even, 8, {1:2,7:2})),
]
red = lambda i,j: 4 <= (i-j)%11 <= 7
V = range(11)
cliques = [s for h in range(1,12) for s in combinations(V,h)
           if not any(red(i,j) for i,j in combinations(s,2))]
triangles = [s for s in combinations(V,3) if all(red(i,j) for i,j in combinations(s,2))]
assert not triangles

# Maximal all-blue rectangles of types, allowing the two sides to overlap.
def common(S):
    return tuple(j for j in V if all(not red(i,j) for i in S))
rects = set()
for mask in range(1, 1<<11):
    A = tuple(i for i in V if mask>>i&1)
    B = common(A)
    if B:
        rects.add((common(B),B))
print("type triangles", len(triangles), "maximal oriented rectangles", len(rects), flush=True)

def cut_search(ell, w):
    n = sum(w)
    e = sum(w[i]*w[j] for i,j in combinations(V,2) if red(i,j))
    slack = e - comb(n-ell+2,2)
    a, b = (ell-1)//2, (ell-2)//2  # column and row deletion rounds
    assert a+b == ell-2
    shape = tuple(v+1 for v in w)
    digit = np.ogrid[tuple(slice(h) for h in shape)]
    def total(S):
        return sum((digit[i].astype(np.int8) for i in S), np.int8(0))
    p = total(V)
    def capcol(j):
        return np.minimum(a, np.minimum(j-1,n-j+1))
    def caprow(j):
        return np.minimum(b, np.minimum(n-j,j-1))
    # A path in the count lattice is a word. At every cut forbid a
    # completely blue rectangle with enough vertices on both sides.
    ok = np.ones(shape,dtype=bool)
    for A,B in sorted(rects):
        if sum(w[i] for i in A) >= (ell+1)//2 and sum(w[i] for i in B) >= ell//2:
            ok &= ~((total(A) >= (ell+1)//2) &
                    (sum(w[i] for i in B)-total(B) >= ell//2))
    # For a vertex placed at position j, column j can be used in at
    # most capcol(j) rounds and row j in at most caprow(j). Each missing
    # blue neighbour below/above these quotas forces a distinct unused
    # deletion slot. The total unused slots of an avoider equal slack.
    # Run a shortest-path DP, saturating at slack+1. Vectorize over
    # consecutive lattice layers; take only predecessor states.
    stride = np.array([int(np.prod(shape[i+1:],dtype=np.int64)) for i in V])
    pf = p.ravel()
    order = np.argsort(pf,kind="stable")
    starts = np.searchsorted(pf[order],np.arange(n+2))
    ok = ok.ravel()
    dist = np.full(pf.size,slack+1,np.uint8)
    dist[0] = 0
    predb = [[j for j in V if not red(i,j)] for i in V]
    degb = [sum(w[j] for j in J)-1 for J in predb]
    viable = [1]
    for k in range(1,n+1):
        ids = order[starts[k]:starts[k+1]]
        ids = ids[ok[ids]]
        ds = ((ids[None,:]//stride[:,None]) % np.array(shape)[:,None]).astype(np.int8)
        best = dist[ids].copy()
        for i in V:
            active = ds[i]>0
            if not active.any():
                continue
            idx = np.flatnonzero(active)
            prev = dist[ids[idx]-stride[i]]
            idx = idx[prev<=slack]
            if not len(idx):
                continue
            before = ds[np.ix_(predb[i],idx)].sum(axis=0,dtype=np.int16)-1
            cost = (np.maximum(0,capcol(k)-before)
                    + np.maximum(0,caprow(k)-(degb[i]-before)))
            best[idx] = np.minimum(best[idx], dist[ids[idx]-stride[i]]+cost)
        dist[ids] = best
        viable.append(int((best<=slack).sum()))
    result = int(dist[-1])
    print("ell",ell,"weights",w,"red",e,"slack",slack,
          "omegaBlue",max(sum(w[i] for i in S) for S in cliques),
          "rectangle-legal cuts",int(ok.sum()),"of",len(ok),
          "reachable cuts",sum(viable),"terminal capped deficit",result,
          "first empty layer",next((i for i,v in enumerate(viable) if not v),None),
          flush=True)

for ell,w in cases[:-1]:
    cut_search(ell,w)

# For the seed family, test heavy-only projections first. If one already
# contains a blue AP20, every possible insertion of the eight outsiders
# fails. The nonempty expansions are enumerated by runs, not by duplicate
# choices of where to split a run of equal seed digits.
from itertools import groupby, product, islice
from random import Random
seed = tuple(2*int(c) for c in "001010114414442423232323")
runs = [(d,len(tuple(g))) for d,g in groupby(seed)]
def comps(s,k):
    if k==1:
        yield (s,)
    else:
        for i in range(s+1):
            for tail in comps(s-i,k-1):
                yield (i,)+tail
choices = [list(comps(8-seed.count(d),sum(x==d for x,m in runs))) for d in even]
print("seed runs",runs,"choices per heavy type",list(map(len,choices)),flush=True)

def counts(word,ell):
    n = len(word)
    blue = np.triu(np.array([[not red(x,y) for y in word] for x in word]),1)
    L = R = blue.astype(np.int64)
    for t in range(3,ell+1):
        L,R = (blue*(np.cumsum(R[::-1],axis=0)[::-1]-R),
               blue*(np.cumsum(L,axis=1)-L))
    return int(L.sum())

rng = Random(413)
sample = set()
nexp = int(np.prod(list(map(len,choices))))
while len(sample)<min(1200,nexp):
    sample.add(tuple(rng.randrange(len(c)) for c in choices))
h = Counter()
for indices in sorted(sample):
    alloc = {d:iter(choices[j][indices[j]]) for j,d in enumerate(even)}
    word = [d for d,m in runs for _ in range(m+next(alloc[d]))]
    h[counts(word,20)] += 1
print("seed heavy-only projections: total",nexp,"examined",sum(h.values()),
      "zero AP20",h[0],"min count",min(h),"max count",max(h),flush=True)
```
