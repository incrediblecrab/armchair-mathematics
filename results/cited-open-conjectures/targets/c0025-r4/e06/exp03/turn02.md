```python
import numpy as np
from itertools import product
from pathlib import Path
from collections import deque

# G2(4) on the six-dimensional quotient of the trace-zero split octonions.
# Coordinates are (u,v) in F4^3 + F4^3; 2 represents w, with w^2=w+1.
M = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
V = np.array(list(product(range(4), repeat=6)), dtype=np.uint8)
weights = 4**np.arange(5,-1,-1)
def canonical(v):
    return np.minimum.reduce([M[t,v] @ weights for t in (1,2,3)])
codes = np.unique(canonical(V[1:]))
V = V[codes]
assert len(V) == 1365
def perm(v):
    p = np.searchsorted(codes, canonical(v)).astype(np.int32)
    assert np.unique(p).size == 1365
    return p
gens = [perm(V[:,[1,2,0,4,5,3]])]
for t in (1,2):
    W = V.copy()
    W[:,0] ^= M[t,V[:,1]]
    W[:,4] ^= M[t,V[:,3]]
    gens.append(perm(W))
gens.append(perm(V[:,[3,4,5,0,1,2]]))
W = V.copy()
W[:,0] ^= V[:,3]
W[:,4] ^= V[:,2]
W[:,5] ^= V[:,1]
gens.append(perm(W))

def subset_orbit(seed, limit):
    rows = [np.sort(np.array(seed, dtype=np.int32))]
    ids = {rows[0].tobytes(): 0}
    out = [[] for _ in gens]
    for row in rows:
        for i,p in enumerate(gens):
            nxt = np.sort(p[row])
            key = nxt.tobytes()
            if key not in ids:
                if len(rows) == limit:
                    return None
                ids[key] = len(rows)
                rows.append(nxt)
            out[i].append(ids[key])
    return np.array(out, dtype=np.int32), np.array(rows)

# One hexagon line: span of (e1,0) and (0,e2).
line = []
for a,b in [(1,t) for t in range(4)] + [(0,1)]:
    w = np.array([[a,0,0,0,b,0]], dtype=np.uint8)
    line.append(np.searchsorted(codes, canonical(w))[0])
lines = subset_orbit(line, 1365)
assert lines is not None and len(lines[1]) == 1365

# Locate the index-416 action without any downloaded J2 generators.
# A random pair in a conjugate of J2 cannot be transitive on 1365
# points (13 does not divide |J2|). Test invariant subsets exactly.
rng = np.random.default_rng(20261202)
pool = [gens[i%5].copy() for i in range(24)]
def random_perm():
    for _ in range(12):
        i,j = map(int,rng.choice(len(pool), size=2, replace=False))
        pool[i] = pool[i][pool[j]]
    return pool[int(rng.integers(len(pool)))]
for _ in range(80):
    random_perm()
def orbits(a,b):
    seen = bytearray(1365)
    result = []
    for i in range(1365):
        if seen[i]:
            continue
        row = [i]
        seen[i] = 1
        for x in row:
            for y in (a[x],b[x]):
                if not seen[y]:
                    seen[y] = 1
                    row.append(int(y))
        result.append(row)
    return result

X = None
for trial in range(12000):
    a,b = random_perm(),random_perm()
    orbs = orbits(a,b)
    if len(orbs) > 20 or any(604800 % len(o) for o in orbs):
        continue
    for o in sorted(orbs,key=len):
        if len(o) <= 1:
            continue
        test = subset_orbit(o,416)
        if test is not None and len(test[1]) == 416:
            X = test
            print("Index-416 subset orbit found; trial, pair orbit lengths, seed length:",
                  trial, sorted(map(len,orbs)), len(o))
            break
    if X is not None:
        break
assert X is not None, "index-416 subset orbit not found"
P = np.array(gens)
L = lines[0]
A = X[0]
np.savez_compressed("suz_local_actions.npz", P=P, L=L, A=A, seed=X[1][0])
print("Generator arrays (projective points, hexagon lines, J2 cosets):",
      P.shape, L.shape, A.shape)
print("Reconstruction seed (indices into lexicographically minimal scalar representatives):",
      X[1][0].tolist())
```
