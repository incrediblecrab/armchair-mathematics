```python
from itertools import product
from math import comb, sqrt
from collections import Counter
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

def K(n,k,j):
    return sum((-1)**i * comb(j,i)*comb(n-j,k-i)
               for i in range(k+1) if i<=j and k-i<=n-j)

heavy = np.arange(16)
H = np.array([[(-1)**int(s&x).bit_count() for x in range(16)] for s in range(16)])
ht = np.array([s.bit_count() for s in range(16)])
tables = 1-2*((np.arange(65536)[:,None]>>heavy)&1)
walsh = tables @ H.T
hd = np.max(np.where(walsh!=0, ht, 0),axis=1)
level = np.array([walsh[:,ht==k].sum(axis=1) for k in range(5)]).T
print("unrestricted Walsh numerator:",sum(comb(5,j)*sum(abs(2*(4-2*ht)+5-2*j)) for j in range(6)))
for d in range(1,14):
    v=np.unique(level[hd<=d//4],axis=0)
    cols=[(j,q) for j in range(6) for q in v]
    obj=np.array([(5-2*j)*q[0]+2*q[1] for j,q in cols])
    rows=[[int(j==t) for j,q in cols] for t in range(6)]
    rhs=[comb(5,j) for j in range(6)]
    for k in range(d//4+1):
        for l in range(6):
            if k+l==0 or 4*k+l>d:
                rows.append([q[k]*K(5,l,j) for j,q in cols]); rhs.append(0)
    A=np.array(rows)
    res=linprog(-obj,A_eq=A,b_eq=rhs,bounds=(0,None),method="highs")
    upper=-res.fun
    print("d",d,"profiles",len(v),"LP upper",round(upper,5),"threshold",round(512*sqrt(d),3),end=" ")
    if upper>=512*sqrt(d)-1e-7:
        r=milp(-obj,integrality=np.ones(len(cols)),bounds=Bounds(0,np.inf),
               constraints=LinearConstraint(A,rhs,rhs),options={"time_limit":5,"mip_rel_gap":0})
        print("MILP upper",-r.mip_dual_bound if r.mip_dual_bound is not None else r.message)
    else:
        print()
```

