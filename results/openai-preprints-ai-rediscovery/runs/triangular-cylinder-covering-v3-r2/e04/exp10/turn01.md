```python
import itertools, math
import numpy as np
from scipy import sparse
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

V = np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)], dtype=int)
D = [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]
def instance(n):
    k = np.array(list(itertools.product(range(-n,n), repeat=3)), dtype=int)
    k = k[np.all(k @ V.T + np.minimum(V,0).sum(axis=1) >= -n, axis=1)]
    parts, groups, labels = [], [], []
    for i,d in enumerate(D):
        keys = np.cross(k,d)
        uniq, inv = np.unique(keys, axis=0, return_inverse=True)
        parts.append(sparse.csr_matrix((np.ones(len(k)),(np.arange(len(k)),inv)),shape=(len(k),len(uniq))))
        groups.extend([i]*len(uniq))
        labels.extend((i,tuple(q)) for q in uniq)
    return k, sparse.hstack(parts,format="csr"),np.array(groups),labels
k,A,g,labels = instance(8)
w = np.where(g<3,1.,1/math.sqrt(2))
res = linprog(w,A_ub=-A,b_ub=-np.ones(len(k)),bounds=(0,None),method="highs")
print("sites, lines:", A.shape, "lines by direction:", np.bincount(g))
print("LP in units delta^2:", res.fun, "physical:", res.fun/64, "sharp target in lattice units:",64*math.sqrt(2))
print("LP fractional lines:", ((res.x>1e-7)&(res.x<1-1e-7)).sum())
print("LP fractional counts by direction:",np.bincount(g,weights=res.x))
for ids in [(3,4),(0,1),(3,5),(3,4,0)]:
    mask=np.isin(g,ids)
    r=linprog(w[mask],A_ub=-A[:,mask],b_ub=-np.ones(len(k)),bounds=(0,None),method="highs")
    print(ids, "cost",r.fun, "fractional lines",np.count_nonzero((r.x>1e-7)&(r.x<1-1e-7)))
```

