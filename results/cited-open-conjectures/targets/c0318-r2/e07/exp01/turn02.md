```python
from pathlib import Path
import sys, time, shutil
import numpy as np

P = Path("/tmp/kalai15_three_stars_rytbdr6m")
sys.path.insert(0, str(P))
import experiment as e
e.load()
start = time.monotonic()

def bit(i, j):
    return e.edge(*sorted((i % 15, j % 15)))

def avoids(lo, hi, mask):
    return ((lo & np.uint64(mask & e.MASK)) |
            (hi & np.uint64(mask >> 45))) == 0

def count_faces(lo, hi, bins):
    # F[i,h] counts fillings of the interval i,...,i+h, also
    # requiring its closing edge to be allowed. Boundary sides are free.
    starts = range(15) if bins else range(1, 14)
    F = {(i, 1): np.ones(len(lo), dtype=np.uint32) for i in starts}
    for h in range(2, 14):
        for i in (range(15) if bins else range(1, 15-h)):
            a = np.zeros(len(lo), dtype=np.uint32)
            for k in range(1, h):
                a += F[i, k] * F[(i+k) % 15, h-k]
            c = bit(i, i+h)
            F[i, h] = a * avoids(lo, hi, c if bins else c | e.rot(c))
    return F

L = np.lib.format.open_memmap(P/"leftdegree.npy", mode="w+", dtype="uint32",
                              shape=(len(e.t0),))
R = np.lib.format.open_memmap(P/"rightdegree.npy", mode="w+", dtype="uint32",
                              shape=(len(e.CASES), len(e.u0)))
for i in range(0, len(L), 8192):
    sl = slice(i, i+8192)
    L[sl] = count_faces(e.t0[sl], e.t1[sl], False)[1, 13]
for i in range(0, len(e.u0), 8192):
    sl = slice(i, i+8192)
    F = count_faces(e.u0[sl], e.u1[sl], True)
    for k, (d, s) in enumerate(e.CASES):
        R[k, sl] = F[s, d] * F[(s+d) % 15, 15-d]
L.flush()
R.flush()

print("Columns: (start,length), |Q|, edges, left/right isolated among Q/eligible bins,"
      " min positive left/right degree, left degree <=32, <=512.", flush=True)
for k, (d, s) in enumerate(e.CASES):
    q, r = e.instance(d, s)
    dl, dr = L[q], R[k, r]
    edges = int(dl.sum(dtype=np.uint64))
    assert edges == int(R[k].sum(dtype=np.uint64)) == int(dr.sum(dtype=np.uint64))
    print((s,d), len(q), edges, (int((dl==0).sum()), int((dr==0).sum())),
          (int(dl[dl>0].min()) if np.any(dl) else None,
           int(dr[dr>0].min()) if np.any(dr) else None),
          int((dl<=32).sum()), int((dl<=512).sum()), flush=True)
print("DP seconds", round(time.monotonic()-start,1), "C++ compiler", shutil.which("c++"))
```
