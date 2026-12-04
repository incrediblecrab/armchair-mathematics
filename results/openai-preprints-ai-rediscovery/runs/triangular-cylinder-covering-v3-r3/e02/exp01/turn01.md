```python
from itertools import combinations, product
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

pairs = tuple(combinations(range(4), 2))

def compositions(s, d=4):
    if d == 1:
        yield (s,)
    else:
        for i in range(s + 1):
            for tail in compositions(s-i, d-1):
                yield (i,) + tail

def instance(n):
    tiles = [(i,j,a,b,h) for i,j in pairs for a in range(n)
             for b in range(n-a) for h in range(1 + int(a+b <= n-2))]
    ids = {t:i for i,t in enumerate(tiles)}
    cells, col = [], []
    for r in range(1, min(3,n)+1):
        # f/16 are fractional barycentric parts. For r=2,
        # f0+fj-16 = 2*s_j, independently for j=1,2,3.
        fs = ([(4*r,)*4] if r != 2 else
              [(8+s+t+u, 8+s-t-u, 8-s+t-u, 8-s-t+u)
               for s,t,u in product((-1,1), repeat=3)])
        for k in compositions(n-r):
            for f in fs:
                assert sum(f)==16*r and all(0<x<16 for x in f)
                assert all(f[i]+f[j]!=16 for i,j in pairs)
                cells.append((k,f))
                col.extend(ids[i,j,k[i],k[j],int(f[i]+f[j]>16)] for i,j in pairs)
    M = csr_matrix((np.ones(len(col)), (np.repeat(np.arange(len(cells)),6),col)),
                   shape=(len(cells),len(tiles)))
    return tiles,cells,M

for n in (2,4,6,8):
    tiles,cells,M = instance(n)
    lp = linprog(np.ones(len(tiles)), A_ub=-M, b_ub=-np.ones(len(cells)),
                 bounds=(0,None),method="highs")
    assert lp.success
    print(n, M.shape, "LP", lp.fun, "target", n*n//2-1,
          "dual positive values", Counter(round(x,7) for x in -lp.ineqlin.marginals if x>1e-8))
```
