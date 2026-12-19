```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="trace10_"))
module = work / "search10.py"
module.write_text(r'''
import numpy as np
from functools import lru_cache
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

M, FULL, LIMIT = 31, 1023, 210
X = np.arange(1024, dtype=np.int16)
P = X[np.array([i.bit_count() == 5 for i in range(1024)])]
T = np.array([[x for x in range(1024) if x & int(s) == x] for s in P],
             dtype=np.int16)
meet = P[:, None] & X
C = np.array([np.searchsorted(ts, row) for ts, row in zip(T, meet)],
             dtype=np.int32)
C += 32 * np.arange(len(P), dtype=np.int32)[:, None]
omit = T == (P[:, None] & M)
G = csr_matrix(((X[:, None] & X) == X[:, None]) & (X[:, None] != X))
root = X[(((X & M) != X) & ((X & M) != M)) | (X == M)]
cells0 = (M, FULL ^ M)

def width(a):
    g = G[a][:, a]
    p = maximum_bipartite_matching(g, perm_type="column")
    free = p < 0
    w = int(free.sum())
    if w <= LIMIT:
        return w, None
    # Alternating reachability; traversing a matched edge forward as
    # well only leads back to the same left vertex.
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
def representatives(cells):
    ok = ~omit
    for b in cells:
        unused = (P[:, None] ^ T) & b
        ok &= (unused == 0) | ((T & b) < (unused & -unused))
    return ok

def split(cells, s, t):
    parts = (FULL ^ s, s ^ t, t)
    return tuple(sorted(x for b in cells for p in parts if (x := b & p)))

def delete(a, s, t):
    return a[(a & s) != t]

def examine(a, cells):
    w, A = width(a)
    if A is None:
        return w, 0, None
    counts = np.bincount(C[:, A].ravel(), minlength=252*32).reshape(252, 32)
    shattered = np.all(counts != 0, axis=1)
    h = int(shattered.sum())
    if not h:
        f = list(map(int, A[:211]))
        assert M in A
        if M not in f:
            f[-1] = M
        assert len(set(f)) == 211 and M in f
        assert not any(x != y and x & y == x for x in f for y in f)
        missing = []
        for s in map(int, P):
            traces = {x & s for x in f}
            missing.append(next(t for t in range(1024)
                                if t & s == t and t not in traces))
        print("COUNTEREXAMPLE: masks, bit 0 = element 1", f, flush=True)
        print("MISSING: (probe,trace)", list(zip(map(int,P),missing)), flush=True)
        raise SystemExit
    reps = representatives(cells)
    # Choose only among shattered probes. The score affects order, not coverage.
    score = np.where(reps, np.exp2(-np.minimum(counts, 40)/5), 0).sum(axis=1)
    i = int(np.argmin(np.where(shattered, score, np.inf)))
    s = int(P[i])
    js = sorted(np.flatnonzero(reps[i]), key=lambda j: (-counts[i,j], int(j)))
    return w, h, (s, [int(T[i,j]) for j in js])
''', encoding="ascii")

import sys, time
from collections import Counter
sys.path.insert(0, str(work))
import search10 as z

print("MODULE", module, flush=True)
print("Root allowed vertices:", len(z.root), flush=True)
start = time.monotonic()
frontier = [((), z.cells0)]
for depth in range(4):
    following, widths, probes, arities = [], Counter(), [], Counter()
    for path, cells in frontier:
        a = z.root
        for s, t in path:
            a = z.delete(a, s, t)
        w, h, branch = z.examine(a, cells)
        widths[w] += 1
        if branch is not None:
            s, ts = branch
            probes.append(h)
            arities[len(ts)] += 1
            if depth < 3:
                following.extend((path + ((s,t),), z.split(cells,s,t)) for t in ts)
        if depth <= 1:
            print("PATH", path, "width", w, "shattered", h,
                  "next (probe, trace reps)", branch, flush=True)
    print("DEPTH", depth, "nodes", len(frontier), "width histogram",
          sorted(widths.items()), "shattered range on live nodes",
          (min(probes), max(probes)) if probes else None,
          "branch arities", sorted(arities.items()),
          "elapsed", round(time.monotonic()-start, 2), flush=True)
    frontier = following
```
