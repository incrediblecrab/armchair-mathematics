```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

def digits(n, r):
    return (np.arange(n)[:, None] // (3 ** np.arange(r)) % 3).astype(np.int16)

# A basis of affine relations is a 2-by-10 matrix. Permuting sites
# permutes its columns; changing its row basis acts by GL(2,3).
P = digits(9, 2)
gl = []
for entries in product(range(3), repeat=4):
    a,b,c,d = entries
    if (a*d-b*c) % 3:
        M = np.array(entries).reshape(2,2)
        gl.append(tuple(((P @ M % 3) @ [1,3]).tolist()))
seen, reps = set(), []
for t in combinations_with_replacement(range(9), 10):
    if t in seen:
        continue
    A = P[list(t)]
    if np.any(A.sum(axis=0) % 3):
        continue
    if min(np.count_nonzero(z) for z in ((A @ P[1:].T) % 3).T) < 4:
        continue
    seen.update(tuple(sorted(p[i] for i in t)) for p in gl)
    reps.append(t)
assert len(reps) == 108, len(reps)

def sites(t):
    A = P[list(t)].T
    for i,j in combinations(range(10), 2):
        a,b = A[0,[i,j]]
        c,d = A[1,[i,j]]
        det = (a*d-b*c) % 3
        if det:
            break
    rest = [k for k in range(10) if k not in (i,j)]
    F = np.vstack((np.zeros((1,7), dtype=np.int16), np.eye(7, dtype=np.int16)))
    D = np.empty((10,7), dtype=np.int16)
    D[rest] = F
    D[[i,j]] = (-det * np.array([[d,-b],[-c,a]]) @ A[:,rest] @ F) % 3
    assert not np.any(A @ D % 3)
    return D

n = 3**7
V = digits(n, 7)
pw = 3**np.arange(7)
add = np.zeros((n,n), dtype=np.int16)
for j in range(7):
    add += (pw[j] * ((V[:,j,None] + V[:,j]) % 3)).astype(np.int16)
neg = ((-V % 3) @ pw).astype(np.int16)
E = digits(3**10, 10) - 1
E = E[E.sum(axis=1) == 0]
# Each balanced signed vector pairs all its +1 and -1 sites, then
# matches its remaining sites arbitrarily: this computes exactly U.
print("classes, balanced patterns:", len(reps), len(E), flush=True)
holehist, ubhist, unresolved = Counter(), Counter(), []
for idx,t in enumerate(reps):
    D = sites(t)
    inU = np.bincount(((E @ D % 3) @ pw), minlength=n) != 0
    H = np.flatnonzero(~inU)
    assert inU[0] and np.array_equal(inU, inU[neg])
    holehist[len(H)] += 1
    # In a 13-clique each edge must have at least 11 common neighbors.
    # H-v is the neighbor set before deleting loops. Using it can only
    # overestimate the common-neighbor count.
    if len(H):
        corr = np.count_nonzero(~inU[add[:,H]], axis=1)
        graph = (~inU[add]) & (corr[add[:,neg]] >= 11)
        np.fill_diagonal(graph, False)
        live = np.ones(n, dtype=bool)
        while True:
            new = live & (graph[:,live].sum(axis=1) >= 12)
            if np.array_equal(live,new):
                break
            live = new
        left = np.count_nonzero(live)
    else:
        left = 0
    ubhist[int(left > 0)] += 1
    if left:
        unresolved.append((idx,len(H),int(left)))
print("hole counts (size, number of classes):", sorted(holehist.items()))
print("classes with empty/nonempty pruned graph:", sorted(ubhist.items()))
print("unresolved (class, holes, vertices):", unresolved)
```
