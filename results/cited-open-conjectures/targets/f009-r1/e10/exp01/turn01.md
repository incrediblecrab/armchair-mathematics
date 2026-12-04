```python
import itertools as it
from collections import Counter
import numpy as np

V = ((np.arange(32)[:, None] >> np.arange(5)) & 1).astype(np.int16)
G = [[sum(int(V[v, i]) << ((a*i+b) % 5) for i in range(5))
      for v in range(32)] for a in (1, -1) for b in range(5)]
orbits = sorted({tuple(sorted({g[v] for g in G})) for v in range(32)})
reps = [o[0] for o in orbits]
print("Layer mask bit positions, low to high:", reps)

# Every stable face has an exposing functional invariant under its stabilizer
# (average a strictly exposing functional). For reflection i -> -i, use
# coordinates (x0, x1+x4, x2+x3) in the projected configuration.
Y = np.column_stack((V[:,0], V[:,1]+V[:,4], V[:,2]+V[:,3]))
# The pairwise tie planes form an essential central arrangement. Each pointed
# cell of dimension k has k independent extreme rays; their sum is interior.
# Each primitive ray is bounded componentwise by (8,4,4), by the cross
# product of two tie-plane normals bounded by (1,2,2). Thus this grid meets
# the relative interior of EVERY cell, including the origin and all walls.
W = np.array(list(it.product(range(-24,25), range(-12,13), range(-12,13))),
             dtype=np.int16)
S = W @ Y.T
order = S.argsort(axis=1)
sortedS = np.take_along_axis(S, order, axis=1)
ranks = np.empty(S.shape, dtype=np.int8)
np.put_along_axis(ranks, order,
                  np.cumsum(np.diff(sortedS, axis=1, prepend=-1000) != 0, axis=1),
                  axis=1)
_, ix = np.unique(ranks, axis=0, return_index=True)
W = W[ix]
scores = (W @ Y.T, np.array([-1,0,1], dtype=np.int16)[:,None] @ V.sum(1)[None,:])
fixed = (np.array(G[5]) == np.arange(32), np.array(G[1]) == np.arange(32))
print("Exact reflection weak orderings:", len(W))

layers, blind = {}, {}
for mask in range(1, 1 << len(orbits)):
    ids = sorted(v for j,o in enumerate(orbits) if mask >> j & 1 for v in o)
    bad = []
    for score, fx in zip(scores, fixed):
        s = score[:,ids]
        exposed = s == s.max(axis=1)[:,None]
        no_witness = ~np.any(exposed & fx[ids], axis=1)
        # Three distinct binary vertices cannot be collinear.
        if np.any(no_witness & (exposed.sum(axis=1) >= 3)):
            break
        bad.append(no_witness)
    else:
        layers[mask], blind[mask] = ids, bad
print("Face-valid layers:", len(layers), sorted(layers))

# A surviving nonconstant layer must contain both constant vertices, by
# maximizing/minimizing weight. Its cyclic orbit spans the four-dimensional
# augmentation summand (Phi_5 is irreducible); the constants give dimension 5.
# Otherwise the layer is contained in the diagonal line.
def nonconstant(m):
    return any(0 < v < 31 for v in layers[m])
assert all(not nonconstant(m) or {0,31} <= set(layers[m]) for m in layers)

counts = Counter()
valid = []
for a,b in it.combinations_with_replacement(layers, 2):
    if not (nonconstant(a) or nonconstant(b)):
        counts["lower_dim"] += 1
        continue
    # In a mixed face the height coefficient can tie the two layer maxima
    # for any common spatial weight. If neither layer has a fixed maximizer,
    # each supplies >=2 vertices. Rotations fix only constant vertices,
    # which are automatically fixed by all of D5. Remaining nontrivial
    # stabilizers are conjugate to the one reflection tested here.
    if any(np.any(x & y) for x,y in zip(blind[a],blind[b])):
        counts["mixed_face_failure"] += 1
    else:
        counts["face_valid"] += 1
        valid.append((a,b))
print("Unordered pair counts (including equal layers):", dict(counts))
print("Face-valid partners b >= a, in the layer-mask encoding:")
for a in layers:
    bs = [b for x,b in valid if x == a]
    if bs:
        print(a, bs)
```
