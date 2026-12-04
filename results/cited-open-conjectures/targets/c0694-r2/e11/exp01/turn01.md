```python
import itertools
import math
import tempfile
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.sparse.csgraph import connected_components, breadth_first_order

work = Path(tempfile.mkdtemp(prefix="s16_tree_lift_", dir=".")).resolve()
print("work directory:", work, flush=True)

# A side of the tree above its eight cherries is an unordered balanced
# hierarchy on eight labeled vertices. Canonicalize it by sorting siblings.
def tree_codes(a):
    a = np.asarray(a, dtype=np.uint32).copy().reshape(-1, 8)
    for width in (1, 2, 4):
        b = a.reshape(-1, 2, width)
        flip = b[:, 0, 0] > b[:, 1, 0]
        b[flip] = b[flip, ::-1, :]
    return a @ (8 ** np.arange(7, -1, -1, dtype=np.uint32))

perms = np.array(list(itertools.permutations(range(8))), dtype=np.uint8)
codes, first = np.unique(tree_codes(perms), return_index=True)
assert len(codes) == 315
trees = np.array([[(int(c) >> (3*i)) & 7 for i in range(7, -1, -1)]
                  for c in codes], dtype=np.uint8)
m = len(trees)

@lru_cache(None)
def act(r):
    return np.searchsorted(codes, tree_codes(np.asarray(r)[trees])).astype(np.int32)

def partitions(n, top):
    if n == 0:
        yield ()
    for k in range(min(n, top), 0, -1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

types = list(partitions(8, 8))
identity = tuple(range(8))

# Contract matched leaf edges and sibling pairs: the resulting bipartite
# multigraph is a union of alternating cycles. Its type is a partition of 8.
def standard(lam):
    g = list(range(16))
    b = 0
    for k in lam:
        for i in range(k):
            g[2*(b+i)+1] = 2*(b+(i-1) % k)+1
        b += k
    return g

def generators(lam):
    b = 0
    for j, k in enumerate(lam):
        if k >= 2:
            r = list(identity)
            r[b:b+k] = [b+(i+1) % k for i in range(k)]
            yield tuple(r), tuple(r)
            l, r = list(identity), list(identity)
            l[b:b+k] = [b+(-i) % k for i in range(k)]
            r[b:b+k] = [b+(-1-i) % k for i in range(k)]
            yield tuple(l), tuple(r)
        if j and lam[j-1] == k:
            r = list(identity)
            r[b-k:b+k] = list(range(b, b+k)) + list(range(b-k, b))
            yield tuple(r), tuple(r)
        b += k

def normalize(g):
    inv = [0]*16
    for i, x in enumerate(g):
        inv[x] = i
    seen, cycles = set(), []
    for s in range(8):
        if s in seen:
            continue
        e, left, right = 2*s, [], []
        while e//2 not in seen:
            seen.add(e//2)
            left.append(e//2)
            right.append(g[e]//2)
            e = inv[g[e] ^ 1] ^ 1
        assert e == 2*s
        cycles.append((len(left), left, right))
    cycles.sort(key=lambda c: -c[0])
    l, r, b = [0]*8, [0]*8, 0
    for k, left, right in cycles:
        for j in range(k):
            l[left[j]] = r[right[j]] = b+j
        b += k
    return tuple(c[0] for c in cycles), tuple(l), tuple(r)

maps, reps, masses, starts = {}, {}, [], {}
orbit_count = 0
for lam in types:
    # Paired tree hierarchies are equivalent precisely under side-preserving
    # cycle automorphisms. A doubled edge has an extra invisible leaf flip.
    edges = [(act(l)[:, None]*m + act(r)[None, :]).ravel()
             for l, r in generators(lam)]
    cols = np.concatenate(edges)
    rows = np.tile(np.arange(m*m, dtype=np.int32), len(edges))
    graph = sparse.coo_matrix((np.ones(len(cols), np.uint8), (rows, cols)),
                              shape=(m*m, m*m)).tocsr()
    cnt, labels = connected_components(graph, directed=False)
    _, rep, size = np.unique(labels, return_index=True, return_counts=True)
    starts[lam] = orbit_count
    maps[lam] = labels.reshape(m, m) + orbit_count
    reps[lam] = np.divmod(rep, m)
    orbit_count += cnt
    aut = math.prod(2*k for k in lam) * math.prod(
        math.factorial(lam.count(k)) for k in set(lam))
    num = (2**30)*size.astype(np.int64)
    assert np.all(num % aut == 0)
    masses.extend(num // aut)

mass = np.array(masses, dtype=np.int64)
assert mass.sum() == math.factorial(16)
print("double cosets:", orbit_count, "total size:", int(mass.sum()), flush=True)

# Precompute the 120 left-transposition steps in each cycle labeling,
# transporting both upper trees along the induced canonical relabeling.
pieces = []
swaps = list(itertools.combinations(range(16), 2))
for lam in types:
    x, y = reps[lam]
    g = standard(lam)
    dest = np.empty((len(x), 120), dtype=np.int32)
    for j, (a, b) in enumerate(swaps):
        g[a], g[b] = g[b], g[a]
        mu, l, r = normalize(g)
        dest[:, j] = maps[mu][act(l)[x], act(r)[y]]
        g[a], g[b] = g[b], g[a]
    block = sparse.csr_matrix((np.ones(dest.size, np.int32), dest.ravel(),
                               120*np.arange(len(x)+1, dtype=np.int32)),
                              shape=(len(x), orbit_count))
    block.sum_duplicates()
    pieces.append(block)

A = sparse.vstack(pieces, format="csr")
assert np.all(np.asarray(A.sum(axis=1)).ravel() == 120)
W = A.multiply(mass[:, None]).tocsr()
assert (W != W.T).nnz == 0
natural = int(np.searchsorted(codes, tree_codes([identity])[0]))
root = maps[(1,)*8][natural, natural]
bfs = breadth_first_order(A, root, directed=True, return_predecessors=False)
assert len(bfs) == orbit_count and mass[root] == 32768
A = A[bfs][:, bfs].tocsr()
A.sort_indices()
sparse.save_npz(work / "A.npz", A)
np.savez(work / "states.npz", mass=mass[bfs], bfs=bfs, trees=trees,
         type_id=np.concatenate([np.full(len(reps[t][0]), j, dtype=np.int16)
                                 for j,t in enumerate(types)])[bfs],
         left=np.concatenate([reps[t][0] for t in types])[bfs],
         right=np.concatenate([reps[t][1] for t in types])[bfs])
print("BFS reached:", len(bfs), "nonzero entries:", A.nnz,
      "row sums:", np.unique(np.asarray(A.sum(axis=1))).tolist(),
      "detailed balance: exact", flush=True)
print("double cosets by cycle type:",
      [(t, len(reps[t][0])) for t in types])
```
