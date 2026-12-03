```python
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# In coordinates (x,y,s), the tetrahedron is
# 0 <= s <= 1, 2*s-1 <= x <= s, 0 <= y <= s.
# Physical pixel areas on the 1/n grid are 4*sqrt(2)/n^2
# times (1,1,1/sqrt(3)). Target in these pixel units: n^2/4.
def grid(n, outer):
    for k in range(n):
        X = range(2*k-n, k+1) if outer else range(2*k+2-n, k)
        Y = range(k+1) if outer else range(k)
        if X and Y:
            yield k, X, Y

def matching(n, outer):
    rows, cols, vals, bounds = [], [], [], []
    ids = {}
    triples = []
    baseline = 0
    for k, X, Y in grid(n, outer):
        baseline += min(len(X),len(Y))
        for i in X:
            for j in Y:
                col = len(triples)
                triples.append((i,j,k))
                for p in [(0,j,k),(1,i,k),(2,i,j)]:
                    if p not in ids:
                        ids[p] = len(ids)
                        bounds.append(0 if p[0]==2 else 1)
                    rows.append(ids[p]); cols.append(col); vals.append(1)
    qcol = len(triples)
    for p,r in ids.items():
        if p[0]==2:
            rows.append(r); cols.append(qcol); vals.append(-1)
    A = coo_matrix((vals,(rows,cols)),shape=(len(ids),qcol+1)).tocsr()
    # Total mass = sum of layerwise upper bounds, so every smaller side
    # saturates. Minimize peak load on a third-direction pixel.
    c = np.zeros(qcol+1); c[-1] = 1
    eq = np.ones((1,qcol+1)); eq[0,-1] = 0
    sol = linprog(c,A_ub=A,b_ub=bounds,A_eq=eq,b_eq=[baseline],
                  bounds=(0,None),method="highs")
    assert sol.success, sol.message
    print(("outer" if outer else "inner"), "n",n,"boxes",qcol,
          "layer cover",baseline,"target",n*n/4,
          "peak",round(sol.fun,9),"vs",round(1/np.sqrt(3),9),flush=True)

for n in (6,10,16,24):
    for outer in (False,True):
        matching(n,outer)
```
