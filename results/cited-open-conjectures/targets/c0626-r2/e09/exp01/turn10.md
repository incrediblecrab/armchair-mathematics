```python
from itertools import product
from math import comb
import numpy as np

# Test actual matrices at (4^7,3^10): three private axes and any
# fourteen of the sixteen vertices in a complementary four-dimensional cube.
# Cube symmetries put the two missing vertices at 0 and a vertex of weight d.
cube = list(product(range(2), repeat=4))
axes = tuple(range(1,5))
masks = np.arange(1 << 14)
pop = np.array([int(t).bit_count() for t in masks])
overall = None
labeled = 0

for d in range(1,5):
    omitted = (1,)*d + (0,)*(4-d)
    V = [v for v in cube if v not in ((0,0,0,0), omitted)]
    # Start with three indexed copies of each vertex.
    C = np.zeros((31,5,5,5,5), dtype=np.int64)
    C[(0,)*5] = 1
    for v in V:
        old = C
        C = old.copy()
        for h in (1,2,3):
            C[h:] += comb(3,h)*np.roll(old[:-h], tuple(h*x for x in v), axis=axes)
    assert all(int(C[h].sum()) == comb(42,h) for h in range(31))
    sums = np.zeros((1 << 14,4),dtype=np.int16)
    for k,v in enumerate(V):
        sums[1<<k:2<<k] = (sums[:1<<k]+v)%5
    neg = tuple((-sums[:,k])%5 for k in range(4))
    # Choosing the extra marked fourth copies on T leaves 30-|T| base picks.
    # The subset zeta transform sums over T contained in the full-site mask.
    totals = C[(30-pop,)+neg].copy()
    for k in range(14):
        a = totals.reshape(-1,2,1<<k)
        a[:,1,:] += a[:,0,:]
    scale = 8*comb(4,d)
    for p in range(4):
        # p private axes full, 7-p full vertices in the cube.
        which = masks[pop==7-p]
        vals = totals[which]
        j = int(np.argmin(vals))
        cand = (int(vals[j]),d,p,int(which[j]))
        if overall is None or cand<overall: overall = cand
        labeled += scale*comb(3,p)*len(which)
        print("missing distance, private full, normalized cases, min N30, max N30:",
              d,p,len(which),int(vals[j]),int(vals.max()))
assert labeled == comb(16,2)*comb(17,7)
print("labeled configurations:",labeled,"global minimum (N30,d,p,mask):",overall)

# Independently verify the minimizing matrix by the requested kernel-word sum.
best,d,p,mask = overall
V = [v for v in cube if v not in ((0,0,0,0),(1,)*d+(0,)*(4-d))]
cap = np.array([3+((mask>>j)&1) for j in range(14)])
H = np.array([(1,)+v for v in V],dtype=np.int64).T.copy()
piv = []
r = 0
for j in range(14):
    rr = np.flatnonzero(H[r:,j]%5)
    if not len(rr): continue
    s = r+int(rr[0])
    H[[r,s]] = H[[s,r]]
    H[r] = (H[r]*pow(int(H[r,j]),-1,5))%5
    for t in range(5):
        if t!=r: H[t] = (H[t]-H[t,j]*H[r])%5
    piv.append(j)
    r += 1
    if r==5: break
assert len(piv)==5
free = [j for j in range(14) if j not in piv]
ways = np.array([[comb(int(c),i) if i<=c else 0 for i in range(5)] for c in cap])
indexed, words = {5:0,30:0},{5:0,30:0}
for start in range(0,5**9,5**6):
    n = np.arange(start,start+5**6)
    w = np.empty((len(n),14),dtype=np.int64)
    w[:,free] = (n[:,None]//(5**np.arange(9)))%5
    w[:,piv] = (-w[:,free]@H[:,free].T)%5
    fits = (w<=cap).all(axis=1)
    lengths = w.sum(axis=1)
    for h in indexed:
        good = w[fits & (lengths==h)]
        words[h] += len(good)
        indexed[h] += int(ways[np.arange(14),good].prod(axis=1).sum())
assert indexed=={5:0,30:best} and best>0
print("minimizer core capacities (lexicographic surviving vertices):",cap.tolist())
print("minimizer private capacities:",[4]*p+[3]*(3-p))
print("fitting kernel words and indexed counts:",words,indexed)
```
