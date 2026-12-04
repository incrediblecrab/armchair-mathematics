```python
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix
from math import sqrt

# u=(1+x+2s)/4, v=(1+x-2s)/4, z=|w|. Domain u,v,z>=0, u+v+z<=1.
# With the common factor 4/n² removed, C triangles cost 1/2;
# (u+v,z) stripes cost 1, (u,z) and (v,z) stripes cost 2/sqrt(3).
def make(n):
    keys, costs, rows = {}, [], []
    def col(key,c):
        if key not in keys:
            keys[key]=len(costs); costs.append(c)
        return keys[key]
    for i in range(n):
        for j in range(n-i):
            for p in (0,1):
                d=i+j+p
                if d>=n: continue
                C=col(('C',i,j,p),.5)
                for k in range(n-d):
                    rows.append((C,col(('X',d,k),1),col(('U',i,k),2/sqrt(3)),
                                 col(('V',j,k),2/sqrt(3))))
    idx=np.array(rows)
    A=coo_matrix((np.ones(idx.size),(np.repeat(np.arange(len(rows)),4),idx.ravel())),
                 shape=(len(rows),len(costs))).tocsr()
    return keys,np.array(costs),A

for n in [4,8,12,16,24,32]:
    keys,c,A=make(n)
    lp=linprog(c,A_ub=-A,b_ub=-np.ones(A.shape[0]),bounds=(0,None),method="highs")
    print(n,lp.message,"LP",round(lp.fun*4/n**2,10),
          "tilt cost",round(4/n**2*sum(c[q]*lp.x[q] for key,q in keys.items() if key[0] in ('U','V')),9),
          flush=True)
    if n<=12:
        ip=milp(c,integrality=np.ones(len(c)),bounds=Bounds(0,1),
                constraints=LinearConstraint(A,1,np.inf),options={'time_limit':15})
        print("  binary",ip.message,ip.fun*4/n**2 if ip.x is not None else None,flush=True)
```
