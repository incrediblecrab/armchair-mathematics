```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import json, time, tempfile, importlib.util
from pathlib import Path
from math import gcd
from functools import reduce
import numpy as np
from scipy.optimize import linprog

src = Path("k4_edge_root_cotgtq3p.npz")
with np.load(src, allow_pickle=False) as t:
    target, bad, D = t["target"], t["bad"], t["D"]
    meta = json.loads(t["meta"].item())
    F = [t[f"F{i}"] for i in range(len(meta))]
den = 5898240
b = target.astype(float)/(720*den)
print("Optional SDP packages:", [s for s in ("cvxpy","clarabel","cvxopt","scs") if importlib.util.find_spec(s)], flush=True)

# Search the PSD cone by adding rational squares; floating point only proposes
# directions and multipliers, never decides the final certificate.
keys, cols, scales, seen = [], [], [], set()
def add(key, col):
    scale = int(np.abs(col).max())
    if not scale or key in seen:
        return
    seen.add(key)
    keys.append(key)
    cols.append(col.astype(float)/scale)
    scales.append(scale)

def addvec(i, vec):
    v = np.array(vec, dtype=np.int64)
    nz = np.flatnonzero(v)
    if not len(nz): return
    v //= reduce(gcd, (abs(int(x)) for x in v[nz]))
    if v[nz[0]] < 0: v = -v
    key = (i, tuple(map(int,v)))
    if key not in seen:
        add(key, np.einsum("i,kij,j->k", v, F[i], v))

for j in range(D.shape[1]):
    add((-1,j), D[:,j])
for i, f in enumerate(F):
    eye = np.eye(f.shape[1], dtype=np.int64)
    for j in range(len(eye)):
        addvec(i, eye[j])
        for k in range(j):
            addvec(i, eye[j]+eye[k])
            addvec(i, eye[j]-eye[k])

start = time.monotonic()
with tempfile.NamedTemporaryFile(prefix="k4_rank1_discovery_", suffix=".json", dir=".", delete=False) as f:
    save = Path(f.name)
best = -np.inf
for it in range(120):
    X = np.column_stack(cols+[bad.astype(float)])
    res = linprog(np.r_[np.zeros(len(cols)), -1.], A_ub=X, b_ub=b,
                  bounds=[(0,None)]*len(cols)+[(None,None)], method="highs-ds",
                  options={"primal_feasibility_tolerance":1e-9,
                           "dual_feasibility_tolerance":1e-9,"time_limit":40.})
    if not res.success:
        print("LP stopped:", res.message, flush=True)
        break
    margin = float(res.x[-1])
    if it % 4 == 0 or margin > 0:
        print("iter, columns, min bad-class slack, elapsed:",
              it, len(cols), margin, round(time.monotonic()-start,1), flush=True)
    if margin > best:
        best = margin
        active = np.flatnonzero(res.x[:-1] > 0)
        data = {"source":str(src),"margin":margin,
                "terms":[[keys[j],float(res.x[j]*(720*den)/scales[j])] for j in active]}
        save.write_text(json.dumps(data, separators=(",",":")))
    if margin > 1e-7 or time.monotonic()-start > 235:
        break
    y = -res.ineqlin.marginals
    old = len(cols)
    for i, f in enumerate(F):
        S = np.tensordot(y, f, axes=(0,0))
        w, V = np.linalg.eigh(S)
        for k in np.flatnonzero(w < -1e-8):
            v = V[:,k]/np.max(np.abs(V[:,k]))
            for s in (2,8,64):
                addvec(i, np.rint(s*v))
    if len(cols) == old:
        print("No new separating directions; minimum block eigenvalue =",
              min(np.linalg.eigvalsh(np.tensordot(y,f,axes=(0,0)))[0] for f in F))
        break
print("Best proposed margin, active terms, discovery file:", best,
      len(json.loads(save.read_text())["terms"]) if save.stat().st_size else 0, save.name)
```
