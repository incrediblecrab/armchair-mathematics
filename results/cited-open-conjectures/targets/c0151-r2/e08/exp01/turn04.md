```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"

import math, time
from pathlib import Path
import numpy as np
from scipy.linalg import null_space
from scipy.optimize import linprog

work = next(Path(".").glob("pm2_flags_*/tables.npz")).parent
with np.load(work/"tables.npz") as d:
    den = int(d["den"])
    T = d["T"]/den
    multi = d["multi"].astype(bool)
    L = d["L"].T/den
    V = [d[f"v{i}"].astype(np.int64) for i in range(len(d["blocks"]))]
    C = [d[f"C{i}"].astype(np.int64) for i in range(len(V))]
N = len(T)
basis, CP = [], []
for c,v in zip(C,V):
    active = np.any(c != 0, axis=(0,2))
    E = np.eye(len(v))[:,active]
    if np.any(v[active]):
        E = E@null_space(v[active][None,:])
    basis.append(E)
    CP.append(np.ascontiguousarray((E.T@(c/den)@E).reshape(N,-1).T))
print("block sizes", [E.shape[1] for E in basis],flush=True)

cols, ids, vecs, seen = [], [], [], set()
def add(i,x):
    x = np.array(x,dtype=np.int64)
    g = math.gcd(*map(int,x))
    if not g: return
    x //= g
    if x[np.flatnonzero(x)[0]] < 0: x = -x
    key = i,tuple(x)
    if key in seen: return
    seen.add(key)
    assert V[i]@x == 0
    raw = np.einsum("i,gij,j->g",x,C[i],x,optimize=False)
    scale = np.max(np.abs(raw))
    if scale:
        cols.append(raw/float(scale))
        ids.append(i)
        vecs.append(x)

def rounded(i,z,level):
    v = V[i]
    x = np.rint(z*(level/np.max(np.abs(z)))).astype(np.int64)
    err = v@x
    if err:
        j = np.argmax(v)
        x *= v[j]
        x[j] -= err
    add(i,x)

def save(p):
    pad = np.zeros((len(ids),max(map(len,V))),dtype=np.int64)
    for j,x in enumerate(vecs): pad[j,:len(x)] = x
    np.savez_compressed(work/"cuts.npz",ids=np.array(ids),vecs=pad)
    np.save(work/"dual.npy",p)

for i,E in enumerate(basis):
    for z in E@E.T:
        if np.max(abs(z)) > 1e-9: rounded(i,z,16)
    v = V[i]
    for j in np.flatnonzero(v):
        for k in np.flatnonzero(v[:j]):
            x = np.zeros_like(v)
            x[j],x[k] = v[k],-v[j]
            add(i,x)

start = time.monotonic()
target = T-0.0004*(~multi)
for step in range(150):
    A = np.vstack([L,*cols])
    res = linprog(target,A_ub=-A,b_ub=np.zeros(len(A)),A_eq=np.ones((1,N)),
                  b_eq=[1],bounds=(0,None),method="highs-ds",
                  options={"primal_feasibility_tolerance":1e-9,
                           "dual_feasibility_tolerance":1e-9})
    if not res.success:
        print("LP status",res.message,flush=True)
        break
    p = res.x
    old = len(cols)
    lowest = 0.
    for i,E in enumerate(basis):
        k = E.shape[1]
        if not k: continue
        val,Z = np.linalg.eigh((CP[i]@p).reshape(k,k))
        lowest = min(lowest,val[0])
        for j in np.flatnonzero(val < -1e-10):
            z = E@Z[:,j]
            for level in ((3,16) if val[j] < -1e-6 else (64,)):
                rounded(i,z,level)
    stop = res.fun > -1e-9 or len(cols)==old or time.monotonic()-start > 150
    if step%5==0 or stop:
        print(step,"opt",res.fun,"cuts",len(cols),"min eig",lowest,
              "nonmulti mass",p[~multi].sum(),"seconds",round(time.monotonic()-start,1),flush=True)
        save(p)
    if stop: break
else:
    save(p)
```
