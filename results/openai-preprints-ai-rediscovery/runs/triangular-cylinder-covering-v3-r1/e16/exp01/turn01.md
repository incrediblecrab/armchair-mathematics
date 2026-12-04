```python
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

V = ((3, 1), (-3, -1), (1, -3), (-1, 3))

def grid(n):
    rows, cols, ids, cells = [], [], {}, []
    for k in range(1, n):
        s = k - n//2
        for x in range(-2*(n-k), 2*(n-k)):
            for y in range(-2*k, 2*k):
                i = len(cells)
                cells.append((k,x,y))
                for j,(a,b) in enumerate(V):
                    p = (j,x-s*a,y-s*b)
                    rows.append(i)
                    cols.append(ids.setdefault(p,len(ids)))
    A = sparse.coo_matrix((np.ones(len(rows)),(rows,cols)),
                          shape=(len(cells),len(ids))).tocsr()
    return A,cells,ids

for n in (4,6,8,10,12):
    A,cells,ids = grid(n)
    r = linprog(np.ones(A.shape[1]), A_ub=-A, b_ub=-np.ones(A.shape[0]),
                bounds=(0,None), method='highs', options={'time_limit':30})
    if not r.success:
        print(n,r.message)
        continue
    dual = -r.ineqlin.marginals
    # Round down the dual, then use the exact largest column load as denominator.
    w = np.floor(1000000*np.maximum(dual,0)).astype(np.int64)
    cap = int((A.astype(np.int64).T @ w).max())
    mass = int(w.sum())
    print(n,A.shape,'LP lambda',r.fun/(4*n*n),'positive dual rows',np.count_nonzero(w),
          'integer lower bound M',(mass+cap-1)//cap,
          'excludes?',8*((mass+cap-1)//cap)**2 >= 9*(4*n*n)**2,flush=True)
```
