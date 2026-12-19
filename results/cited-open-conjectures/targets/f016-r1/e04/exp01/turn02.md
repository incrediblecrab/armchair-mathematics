```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import lcm, comb
from time import monotonic
import numpy as np
from scipy.spatial import ConvexHull

start = monotonic()
X = list(product(range(3), repeat=2))
G = [tuple(3*((x+a)%3)+(y+b*x+c)%3 for x,y in X)
     for a,b,c in product(range(3), repeat=3)]
subs = set(combinations(range(9), 4))
O = []
while subs:
    v = min(subs)
    o = {tuple(sorted(g[i] for i in v)) for g in G}
    O.append(o)
    subs -= o
reps = [1,3,4,5,7,8,9,11,12,13,15,24,25,27,28,29,31,56,57,59,60,61,63]

def certified_facets(V):
    # Floating point only proposes normals. Reconstruct supporting faces over Z,
    # then certify completeness by connectedness of every face's facet graph.
    n,d = V.shape
    eq = np.unique(np.round(ConvexHull(V).equations, 8), axis=0)
    H, faces = [], []
    for row in eq:
        scale = max(abs(row[:-1]))
        fr = [Fraction(float(x/scale)).limit_denominator(256) for x in row[:-1]]
        den = lcm(*(x.denominator for x in fr))
        a = np.array([int(x*den) for x in fr], dtype=np.int64)
        vals = V @ a
        b = int(vals.max())
        assert abs(b/den + row[-1]/scale) < 1e-5
        H.append((tuple(map(int,a)), b))
        faces.append(sum(1 << int(i) for i in np.flatnonzero(vals == b)))
    assert len(set(faces)) == len(faces)
    @lru_cache(None)
    def children(s, r):
        if r == 0:
            assert s.bit_count() == 1
            return ()
        cuts = {s & f for f in faces}
        cuts.discard(s)
        cuts.discard(0)
        kids = []
        for u in sorted(cuts, key=int.bit_count, reverse=True):
            if not any((u & v) == u for v in kids):
                kids.append(u)
        assert len(kids) >= 2
        if r == 1:
            assert len(kids) == 2
            for u in kids:
                children(u, 0)
        else:
            incidence = Counter(w for u in kids for w in children(u, r-1))
            assert incidence and set(incidence.values()) == {2}
        return tuple(kids)
    # Strict face chains of length d certify the dimensions. Inductively every
    # ridge of every listed facet is paired, so no unlisted facet is adjacent.
    assert set(children((1 << n)-1, d)) == set(faces)
    children.cache_clear()
    return H

keys = {}
facet_ids = []
for mask in reps:
    ss = sorted(set.union(*(o for i,o in enumerate(O) if mask>>i & 1)))
    V = np.array([[int(i in s) for i in range(8)] for s in ss], dtype=np.int64)
    ids = []
    for a,b in certified_facets(V):
        a = a+(0,)
        shift = Counter(a).most_common(1)[0][0]
        a = tuple(x-shift for x in a)
        b -= 4*shift
        if sum(sorted(a)[-4:]) <= b:
            continue  # automatic on the entire hypersimplex
        key = a+(b,)
        ids.append(keys.setdefault(key, len(keys)))
    facet_ids.append(ids)
print("Certified all 23 H-descriptions. Distinct nonautomatic inequalities:",
      len(keys), "elapsed:", round(monotonic()-start,2), flush=True)
K = np.array(list(keys), dtype=np.int64)
assert 9*8*abs(K[:,:9]).max() < 32768 and 8*abs(K[:,9]).max() < 32768

def identity_counts(m):
    # Compress by row rotations. Two row phases can be prescribed independently
    # by bx+c; the remaining row is kept in every phase. Also quotient by x -> x+1.
    z = m+1
    raw = np.array(list(product(range(z), repeat=3)), dtype=np.int64)
    def encode(R):
        return (R[:,0]*z+R[:,1])*z+R[:,2]
    allids = np.arange(len(raw))
    r1, r2 = encode(raw[:,[1,2,0]]), encode(raw[:,[2,0,1]])
    can = allids[(allids <= r1) & (allids <= r2)]
    orbit = np.where(allids == r1, 1, 3)
    J, L = np.repeat(can,len(can)), np.tile(can,len(can))
    sums = raw.sum(axis=1)
    pair_sums = sums[J]+sums[L]
    pairs = {s:(J[pair_sums==s],L[pair_sums==s]) for s in np.unique(pair_sums)}
    batches = []
    for i in can:
        pair = pairs.get(4*m-sums[i])
        if pair is None:
            continue
        j,k = pair
        keep = (i<=j) & ((i<k) | ((i==k) & (i==j)))
        j,k = j[keep],k[keep]
        w = orbit[i]*orbit[j]*np.where((i==j)&(j==k),1,3)
        for t,rot in enumerate((allids,r1,r2)):
            ok = np.ones(len(k),dtype=bool) if t==0 else orbit[k]==3
            if ok.any():
                batches.append(np.column_stack((np.full(ok.sum(),i),j[ok],rot[k[ok]],w[ok])))
    points = np.concatenate(batches)
    box_count = sum((-1)**j*comb(9,j)*comb(4*m-j*z+8,8)
                    for j in range(10) if 4*m>=j*z)
    assert int(points[:,3].sum()) == box_count
    parts = [(raw @ K[:,i:i+3].T).astype(np.int16) for i in (0,3,6)]
    rhs = (m*K[:,9]).astype(np.int16)
    counts = np.zeros(len(reps),dtype=np.int64)
    for begin in range(0,len(points),1024):
        i,j,k,w = points[begin:begin+1024].T
        ok = parts[0][i]+parts[1][j]+parts[2][k] <= rhs
        for idx,ids in enumerate(facet_ids):
            counts[idx] += w[np.all(ok[:,ids],axis=1)].sum() if ids else w.sum()
    assert counts[-1] == box_count
    return counts

Fid = np.ones((len(reps),9),dtype=np.int64)
for m in range(1,9):
    Fid[:,m] = identity_counts(m)
    print("identity m =",m,"hypersimplex count =",Fid[-1,m],
          "elapsed =",round(monotonic()-start,2),flush=True)
for mask,row in zip(reps,Fid):
    print("Fid",mask,row.tolist())
```
