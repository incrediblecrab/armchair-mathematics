```python
from itertools import product, combinations_with_replacement
from collections import Counter
from math import comb
import numpy as np

F = list(product(range(3), repeat=2))
gl = [tuple(3*((a*x+b*y)%3)+(c*x+d*y)%3 for x,y in F)
      for a,b,c,d in product(range(3), repeat=4) if (a*d-b*c)%3]
bits = ((np.arange(1,512)[:,None] >> np.arange(9)) & 1).astype(np.int8)
sizes = bits.sum(axis=1)
hashweights = np.random.default_rng(907451).bit_generator.random_raw(511)
digits = {}

def placements(Q):
    if Q.count(0) >= 2:
        return
    q = np.array([F[x] for x in Q], dtype=np.int8)
    mask = ((bits @ q) % 3 == 0).all(axis=1)
    U, target = bits[mask], 9-sizes[mask]
    piv = []
    for j,(x,y) in enumerate(q.tolist()):
        if (x or y) and (not piv or (len(piv)==1 and
            (int(q[piv[0],0])*y-int(q[piv[0],1])*x)%3)):
            piv.append(j)
    free = [j for j in range(9) if Q[j] and j not in piv]
    n = len(free)
    if n not in digits:
        digits[n] = ((np.arange(3**n)[:,None] // (3**np.arange(n))) % 3).astype(np.int8)
    A = np.ones((3**n,9), dtype=np.int8)
    A[:,free] = digits[n]
    lo, hi = np.maximum(0,target-6), np.minimum(2,target)
    strict = (lo>0)|(hi<2)
    if strict.any():
        w = (-(A @ U[strict].T)) % 3
        A = A[((lo[strict]<=w)&(w<=hi[strict])).all(axis=1)]
    if not len(A):
        return
    W = (-(A @ U.T)) % 3
    if np.any(4*W.max(axis=0)<target) or np.any(4*W.min(axis=0)>target):
        return
    coeff = hashweights[mask]
    h = W.astype(np.uint64) @ coeff
    goal = np.dot(target.astype(np.uint64), coeff)
    i,j = np.triu_indices(len(A))
    hp = h[i]+h[j]
    order = np.argsort(hp)
    hs = hp[order]
    want = goal-hs[::-1]
    left = np.searchsorted(hs,want)
    for z in np.flatnonzero((left<len(hs)) & (hs[np.minimum(left,len(hs)-1)]==want)):
        p = order[len(hs)-1-z]
        right = np.searchsorted(hs,want[z],side='right')
        for s in order[left[z]:right]:
            if j[p]>i[s]:
                continue
            rows = [i[p],j[p],i[s],j[s]]
            if np.array_equal(W[rows].sum(axis=0),target) and np.all(A[rows].sum(axis=0)%3==1):
                yield A[rows]

# Drop the fourth heavy coordinate on the tag-one hyperplane; the other
# three heavy coordinates and the two quotient coordinates are affine coordinates.
G = np.array(list(product(range(3), repeat=5)), dtype=np.int16)
powers = np.array([81,27,9,3,1])
sub = ((G[None,:,:]-G[:,None,:])%3) @ powers
neg = (-G%3) @ powers
heavy = np.zeros((4,5), dtype=np.int16)
heavy[:3,:3] = np.eye(3,dtype=np.int16)

seen, shape_counts = set(), Counter()
coverage, heavy_coverage, light_coverage = Counter(), Counter(), Counter()
bad_shapes, bad_placements = Counter(), 0
examples = []
min_count = comb(20,10)
nplacements = 0
for Q in combinations_with_replacement(range(9),9):
    if Q in seen:
        continue
    seen.update(tuple(sorted(g[x] for x in Q)) for g in gl)
    for A in placements(Q):
        shape_counts[Q] += 1
        nplacements += 1
        light = np.column_stack((A[:3].T, np.array([F[x] for x in Q])))
        ids = np.vstack((heavy,light)) @ powers
        packets = list(ids[:4])*2 + list(ids[4:])
        dp = np.zeros((11,243),dtype=np.int32)
        dp[0,0] = 1
        for v in packets:
            dp[1:] += dp[:-1][:,sub[v]]
        assert all(int(dp[t].sum())==comb(17,t) for t in range(11))
        counts = dp[10] + 3*dp[9,sub[ids]] + 3*dp[8,sub[neg[ids]]] + dp[7]
        assert np.all(counts.sum(axis=1)==comb(20,10))
        min_count = min(min_count, int(counts.min()))
        cover = np.count_nonzero(counts,axis=1).tolist()
        coverage.update(cover)
        heavy_coverage.update(cover[:4])
        light_coverage.update(cover[4:])
        bad = [i for i,k in enumerate(cover) if k<243]
        if bad:
            bad_placements += 1
            bad_shapes[Q] += len(bad)
            if len(examples)<5:
                examples.append((Q,A.tolist(),[(i,243-cover[i]) for i in bad],
                                 np.flatnonzero(counts[bad[0]]==0)[:20].tolist()))

assert len(seen)==24310 and len(shape_counts)==30 and nplacements==1520
assert sum(coverage.values())==1520*13
print("surviving quotient orbits / normalized placements / marked placements:",
      len(shape_counts),nplacements,sum(coverage.values()))
print("ten-packet sumset cardinality -> marked placements:",sorted(coverage.items()))
print("separately heavy / light anchors:",sorted(heavy_coverage.items()),sorted(light_coverage.items()))
print("minimum indexed ten-packet coefficient over all marks and targets:",min_count)
print("placements with a deficient anchor:",bad_placements)
print("deficient marks by quotient orbit:",sorted(bad_shapes.items()))
print("first deficient examples (Q, four rows, anchor/hole counts, first holes at first bad anchor):",examples)
```
