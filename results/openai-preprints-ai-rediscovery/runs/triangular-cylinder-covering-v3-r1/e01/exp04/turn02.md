```python
from itertools import combinations, product
from math import ceil
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

# Six edge axes: the regular affine image makes all six normalized edge
# lengths 1 simultaneously, so its area ratio is the exact orbit minimum.
# Triangulate each barycentric pair projection by x=i/n,y=j/n,x+y=k/n.
pairs = list(combinations(range(4), 2))
comp = [pairs.index(tuple(k for k in range(4) if k not in p)) for p in pairs]

def run(n):
    cells = [(s,i,j,h) for s in range(6) for i in range(n)
             for j in range(n-i) for h in range(1+(i+j+1<n))]
    ids = {c:k for k,c in enumerate(cells)}
    cols = []
    for r in (1,2,3):
        # r is the sum of the four fractional barycentric coordinates.
        # For r=2 the comparisons in the three complementary-pair
        # partitions are independent locally around (1/2,...,1/2).
        if r == 2:
            signs = [z + tuple(1-z[comp[k]] for k in (3,4,5))
                     for z in product((0,1), repeat=3)]
        else:
            signs = [(int(r==3),)*6]
        for x in range(n-r+1):
            for y in range(n-r+1-x):
                for z in range(n-r+1-x-y):
                    a = (x,y,z,n-r-x-y-z)
                    for h in signs:
                        cols.extend(ids[s,a[i],a[j],h[s]]
                                    for s,(i,j) in enumerate(pairs))
    rows = len(cols)//6
    M = coo_matrix((np.ones(len(cols)), (np.repeat(np.arange(rows),6),cols)),
                   shape=(rows,len(ids))).tocsr()
    # Each closed base triangle costs exactly 1/n². Covering the open
    # chambers suffices since the finite union of these cylinders is closed.
    lp = linprog(np.ones(len(ids)), A_ub=-M, b_ub=-np.ones(rows),
                 bounds=(0,1), method="highs")
    if not lp.success:
        print(n,lp.message)
        return
    print("n",n,"chambers",rows,"LP orbit ratio",round(lp.fun/n**2,10),
          "fractional variables",sum((lp.x>1e-7)&(lp.x<1-1e-7)))
    target = ceil(n*n/2)-1
    if lp.fun <= target+1e-7:
        ip = milp(np.ones(len(ids)),integrality=np.ones(len(ids)),
                  bounds=Bounds(0,1),
                  constraints=[LinearConstraint(M,1,np.inf),
                               LinearConstraint(np.ones((1,len(ids))),0,target)],
                  options={"time_limit":12})
        if ip.x is not None:
            v = np.rint(ip.x).astype(int)
            assert np.min(M@v)>=1 and v.sum()<=target
            print("STRICT INTEGER CERTIFICATE",int(v.sum()),"/",n*n,
                  [c for c,k in ids.items() if v[k]])
        else:
            print("strict-cover search:",ip.message)
for n in (2,3,4,5,6,8,10,12):
    run(n)
```
