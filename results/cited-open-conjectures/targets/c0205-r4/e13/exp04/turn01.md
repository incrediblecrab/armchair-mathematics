```python
from pathlib import Path
from collections import Counter
import shutil
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

# Look for the prior run only in the supplied working directory.
cwd = Path.cwd()
local = [p for p in cwd.iterdir() if not p.name.startswith(".")]
print("Working-directory entries:", sorted(p.name for p in local)[:100])
for p in local:
    if p.is_dir() and not p.is_symlink() and any(
        t in p.name.lower() for t in ("cache", "lift", "k4", "pair", "artifact", "session")
    ):
        print("Possible cache directory:", p.name, sorted(q.name for q in p.iterdir())[:100])
print("Compiler:", shutil.which("c++") or shutil.which("g++"))

masks = (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560)
base = [(u,v) for u,m in enumerate(masks) for v in range(14) if m >> v & 1]
heavy = [(u,v) for u,v in base if u >= 7 and v < 7]
assert len(heavy) == 13
print("Heavy signing bit order:", heavy)

def switches(part):
    inside = [(u,v) for u,v in base if u in part and v in part]
    return [(u,v,x,y) for i,(u,v) in enumerate(inside) for x,y in inside[i+1:]
            if u != x and v != y and u != y and x != v
            and (u,y) not in inside and (x,v) not in inside]
ps, qs = switches(range(7)), switches(range(7,14))
print("Legal P and Q switches:", len(ps), len(qs),
      "opposite-sheet graph/sign combinations:", len(ps)*len(qs)*8192)

# Unswitched control: independent exact matching implementation. In this control
# the global sheet exchange identifies the two lifts of each heavy arc.
F = np.eye(28, dtype=np.int8)
for u,v in base:
    if (u,v) not in heavy:
        F[u,v] = F[u+14,v+14] = 1
rows = np.array([u for u,v in heavy])
heads = np.array([v for u,v in heavy])
hist, first, survivors = Counter(), {}, []
for s in range(8192):
    vs = heads + 14*((s >> np.arange(13)) & 1)
    A = F.copy()
    A[rows,vs] = A[rows+14,(vs+14)%28] = 1
    deficient = 0
    for r,c in zip(rows,vs):
        R = np.flatnonzero(A[:,c] == 0)
        C = np.flatnonzero(A[r,:] == 0)
        assert len(R) == len(C) == 22
        M = A[np.ix_(R,C)]
        mate = maximum_bipartite_matching(csr_matrix(M), perm_type="column")
        if np.any(mate < 0):
            deficient += 1
        else:
            assert len(set(mate.tolist())) == 22 and M[np.arange(22),mate].all()
    hist[deficient] += 1
    first.setdefault(deficient, s)
    if deficient == 13:
        survivors.append(s)
print("Unswitched control: deficient heavy residuals out of 13 -> signings:",
      sorted(hist.items()))
print("Best control signing:", first[max(hist)], "all-heavy survivors:", survivors)
```
