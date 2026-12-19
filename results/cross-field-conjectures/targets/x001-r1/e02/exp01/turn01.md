```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import reduce
from math import gcd
import base64, json, zlib
import numpy as np

def canon(v):
    v = tuple(map(int, v))
    g = reduce(gcd, v, 0)
    if not g:
        return v
    d = g if next(x for x in v if x) > 0 else -g
    return tuple(x // d for x in v)

S = np.array([(1,) + t for t in product((-1, 1), repeat=3)], dtype=np.int64)
rays = set()
for tri in combinations(range(8), 3):
    B = S[list(tri)]
    h = []
    for j in range(4):
        a,b,c = np.delete(B, j, axis=1)
        h.append((-1)**j * int(a @ np.cross(b,c)))
    if any(h):
        assert not np.any(B @ h)
        rays.add(canon(h))
expected = {canon(v) for v in product((-1,0,1), repeat=4)
            if sum(x != 0 for x in v) in (2,4)}
assert rays == expected and len(rays) == 20
R = np.array(sorted(rays), dtype=np.int64)
A = abs(S @ R.T)
index = {tuple(r): i for i,r in enumerate(R)}
G = np.array(sorted({
    tuple(index[canon(r[list(p)] * s)] for r in R)
    for p in permutations(range(4)) for s in S
}), dtype=np.int64)
assert len(G) == 192
Gi = np.argsort(G, axis=1)
bits = np.left_shift(1, G)

def solve_batch(B):
    # Fraction-free Gauss-Jordan on [B|1]. Singular systems are discarded.
    n,k,_ = B.shape
    E = np.concatenate((B,np.ones((n,k,1),dtype=np.int64)),axis=2)
    ids = np.arange(n)
    prev = np.ones(n,dtype=np.int64)
    for j in range(k):
        nz = E[:,j:,j] != 0
        ok = nz.any(axis=1)
        E, ids, prev, nz = E[ok], ids[ok], prev[ok], nz[ok]
        if len(ids) == 0:
            return ids, np.empty((0,k),dtype=np.int64), prev
        t = np.arange(len(ids))
        p = j + nz.argmax(axis=1)
        E[t,j], E[t,p] = E[t,p].copy(), E[t,j].copy()
        piv = E[:,j,j].copy()
        row = E[:,j,:].copy()
        Z = piv[:,None,None]*E - E[:,:,j,None]*row[:,None,:]
        assert not np.any(Z % prev[:,None,None])
        E = Z // prev[:,None,None]
        E[:,j,:] = row
        prev = piv
    assert np.all(np.diagonal(E[:,:,:k],axis1=1,axis2=2) == prev[:,None])
    return ids, E[:,:,-1]*np.sign(prev)[:,None], abs(prev)

# A vertex with k positive coordinates must have k independent tight
# sign inequalities on that support. Enumerate every such subsystem.
vertices = {(1,(0,)*20): 1}
support_counts = {}
for k in range(1,9):
    seen = set()
    supports = []
    for I in combinations(range(20),k):
        mask = sum(1 << i for i in I)
        if mask not in seen:
            supports.append(I)
            seen.update(map(int, bits[:,I].sum(axis=1)))
    support_counts[k] = len(supports)
    tight = np.array(list(combinations(range(8),k)),dtype=np.int64)
    sols = set()
    for start in range(0,len(supports),48):
        Is = np.array(supports[start:start+48],dtype=np.int64)
        C = A.T[Is].transpose(0,2,1)
        B = C[:,tight,:].reshape(-1,k,k)
        ids, nums, dens = solve_batch(B)
        ixs = ids // len(tight)
        vals = (C[ixs] @ nums[:,:,None])[:,:,0]
        good = (nums > 0).all(axis=1) & (vals <= dens[:,None]).all(axis=1)
        for i,num,den in zip(ixs[good],nums[good],dens[good]):
            d = reduce(gcd, map(int,num), int(den))
            w = np.zeros(20,dtype=np.int64)
            w[Is[i]] = num // d
            sols.add((int(den)//d, tuple(map(int,w))))
    for den,w in sols:
        orbit = set(map(tuple,np.array(w)[Gi].tolist()))
        key = den,min(orbit)
        assert np.max(A @ key[1]) == den
        vertices[key] = len(orbit)
    print("support", k, "support_orbits",len(supports),
          "vertex_orbits",sum(sum(x>0 for x in w)==k for d,w in vertices),
          flush=True)

counts = Counter()
maximal = Counter()
for (den,w),size in vertices.items():
    k = sum(x>0 for x in w)
    counts[k] += size
    active = A @ w == den
    if np.any(active) and np.all(A[active].max(axis=0)>0):
        maximal[k] += 1
reps = sorted(vertices, key=lambda dw:(sum(x>0 for x in dw[1]),dw))
print("rays in index order:",R.tolist())
print("vertex counts before symmetry:",sorted(counts.items()))
print("Pareto-maximal vertex orbit counts:",sorted(maximal.items()))
print("total vertices, orbits:",sum(counts.values()),len(reps))
# Each record is [common denominator, 20 integer weight numerators].
data = json.dumps(reps,separators=(',',':')).encode()
print("REPS_Z85",base64.b85encode(zlib.compress(data,9)).decode())
```
