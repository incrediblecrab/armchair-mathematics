```python
import time
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

start = time.monotonic()
M, U, target = 31, 1023, 211
X = np.arange(1024, dtype=np.int16)
P = X[[i.bit_count() == 5 for i in range(1024)]]
T = np.array([[t for t in range(1024) if (t & int(s)) == t] for s in P],
             dtype=np.int16)
C = np.array([np.searchsorted(ts, X & s) for s, ts in zip(P, T)], dtype=np.int32)
C += 32 * np.arange(252, dtype=np.int32)[:, None]
G = csr_matrix(((X[:, None] & X) == X[:, None]) & (X[:, None] != X))
root = X[(((X & M) != X) & ((X & M) != M)) | (X == M)]

def width(a):
    g = G[a][:, a]
    p = maximum_bipartite_matching(g, perm_type="column")
    free = p < 0
    w = int(free.sum())
    if w < target:
        return w, None
    l = free.copy()
    gt = g.T.tocsr()
    while True:
        r = gt @ l
        ll = free | r[p]
        if np.array_equal(ll, l):
            break
        l = ll
    A = a[l & ~r]
    assert len(A) == w and M in A
    return w, A

@lru_cache(maxsize=3000)
def reps(cells):
    ok = T != (P[:, None] & M)
    for b in cells:
        unused = (P[:, None] ^ T) & b
        ok &= (unused == 0) | ((T & b) < (unused & -unused))
    return ok

def split(cells, s, t):
    return tuple(sorted(x for b in cells for p in (U ^ s, s ^ t, t) if (x := b & p)))

def examine(a, cells):
    w, A = width(a)
    if A is None:
        return w, 0, None
    counts = np.bincount(C[:, A].ravel(), minlength=8064).reshape(252, 32)
    shattered = counts.all(axis=1)
    h = int(shattered.sum())
    if not h:
        f = [M] + [int(x) for x in A if x != M][:210]
        assert len(set(f)) == target
        assert all(x == y or (x & y) != x for x in f for y in f)
        cert = []
        for s, ts in zip(P.tolist(), T.tolist()):
            traces = {x & s for x in f}
            cert.append((s, next(t for t in ts if t not in traces)))
        print("COUNTEREXAMPLE masks with bit 0 = element 1:", f, flush=True)
        print("Missing traces (probe,trace):", cert, flush=True)
        raise SystemExit
    ok = reps(cells)
    score = np.where(ok, np.exp2(-np.minimum(counts, 40)/5), 0).sum(axis=1)
    i = int(np.argmin(np.where(shattered, score, np.inf)))
    js = sorted(np.flatnonzero(ok[i]), key=lambda j: (-counts[i,j], int(j)))
    return w, h, (int(P[i]), [int(T[i,j]) for j in js])

hist, shat, arity = (defaultdict(Counter) for _ in range(3))
seeds = []
def census(a, cells, path):
    d = len(path)
    w, h, br = examine(a, cells)
    hist[d][w] += 1
    if br is None:
        return
    s, ts = br
    shat[d][h] += 1
    arity[d][len(ts)] += 1
    if d == 4:
        seeds.append((w, len(ts), path, cells))
        return
    for t in ts:
        census(a[(a & s) != t], split(cells,s,t), path+((s,t),))

census(root, (M,U^M), ())
for d in range(5):
    print("depth", d, "visited", sum(hist[d].values()), "width-pruned",
          sum(v for k,v in hist[d].items() if k < target),
          "live shattered range", (min(shat[d]), max(shat[d])),
          "children", sum(k*v for k,v in arity[d].items()), flush=True)
print("Depth 4 exact width histogram:", sorted(hist[4].items()), flush=True)

# Try to close whole depth-4 branches in increasing width order. Every child
# not closed when the clock expires remains unresolved, regardless of its width.
seeds.sort()
nodes, prunes, closed_by_width = Counter(), Counter(), Counter()
live_h = Counter()
closed = []
for initial_w, _, seed, cells in seeds:
    if time.monotonic() - start >= 270:
        break
    a = root
    for s,t in seed:
        a = a[(a & s) != t]
    stack = [(a, cells, seed)]
    before = sum(nodes.values())
    while stack and time.monotonic() - start < 270:
        a, c, path = stack.pop()
        w, h, br = examine(a,c)
        nodes[len(path)] += 1
        if br is None:
            prunes[w] += 1
            continue
        live_h[h] += 1
        s,ts = br
        stack.extend((a[(a & s) != t], split(c,s,t), path+((s,t),))
                     for t in reversed(ts))
    if stack:
        print("Incomplete seed", seed, "initial width", initial_w,
              "visited", sum(nodes.values())-before, "pending subtrees", len(stack),
              "next path", stack[-1][2], flush=True)
        break
    closed.append((seed, sum(nodes.values())-before))
    closed_by_width[initial_w] += 1
print("Fully closed depth-4 seeds by width:", sorted(closed_by_width.items()),
      "out of", len(seeds), "live seeds", flush=True)
print("First five closed seeds with subtree sizes:", closed[:5], flush=True)
print("DFS visited by depth:", sorted(nodes.items()), "pruned by width:",
      sorted(prunes.items()), "live shattered range:",
      (min(live_h),max(live_h)) if live_h else None, flush=True)
```
