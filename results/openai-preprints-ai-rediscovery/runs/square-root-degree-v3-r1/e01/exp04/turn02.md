```python
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

# C[u,v] sums multilinear coefficients over terms meeting the seven
# positive singleton coordinates in u places and the others in v places.
def bitype(n, integer=False, limit=3):
    m = n-7
    uv = [(u,k-u) for k in range(2,5) for u in range(k+1)]
    H = np.array([[int(u+v==k) for u,v in uv] for k in (2,3,4)])
    h = np.array([-17,10,1])
    rows = [(i,j) for i in range(8) for j in range(m+1)]
    M = np.array([[float(F(comb(i,u)*comb(j,v),comb(7,u)*comb(m,v)))
                   for u,v in uv] for i,j in rows])
    z = np.array([i for i,j in rows])
    if not integer:
        res = linprog(np.zeros(len(uv)),A_ub=np.vstack((M,-M)),
                      b_ub=np.r_[1-z,z],A_eq=H,b_eq=h,
                      bounds=(None,None))
    else:
        res = milp(np.zeros(len(uv)),integrality=np.ones(len(uv)),
                   bounds=Bounds(-np.inf,np.inf),
                   constraints=[LinearConstraint(H,h,h),LinearConstraint(M,-z,1-z)],
                   options={"time_limit":limit,"mip_rel_gap":0.0})
    if res.status == 0 and integer:
        V = [round(x) for x in res.x]
        for i,j in rows:
            expected = i + sum(a*F(comb(i,u)*comb(j,v),comb(7,u)*comb(m,v))
                               for a,(u,v) in zip(V,uv))
            assert 0 <= expected <= 1
        assert list(H @ V) == list(h)
        return V
    return res.status

for n in range(13,33):
    lp = bitype(n)
    ip = bitype(n,True) if lp==0 else "-"
    print(n,lp,ip)
```
