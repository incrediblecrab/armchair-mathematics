```python
from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def orbit_integer_search(n,d,k):
    m=n-k
    cells=[(i,j) for i in range(m+1) for j in range(k+1)]
    cols=[(a,b) for a,b in cells if a+b<=d]
    # Counts of ones in each orbit, as integer linear forms of the
    # aggregate integer Mobius coefficients.
    M=np.array([[C(m-a,i-a)*C(k-b,j-b) for a,b in cols] for i,j in cells])
    sizes=np.array([C(m,i)*C(k,j) for i,j in cells])
    U=np.array([4**(d-a-b) for a,b in cols])
    W=np.array([(a-b)*u for (a,b),u in zip(cols,U)])
    lo=np.zeros(len(cells),dtype=int)
    lo[-1]=1  # mean equation modulo 3 forces g(1,...,1)=1
    constraints=[LinearConstraint(M,lo,sizes),
                 LinearConstraint(U,4**(d-1),4**(d-1))]
    cap=np.array([C(m,a)*C(k,b)*2**max(a+b-1,0) for a,b in cols])
    r=milp(-W.astype(float),integrality=np.ones(len(cols)),
           bounds=Bounds(-cap,cap),constraints=constraints,
           options={"time_limit":5,"mip_rel_gap":0})
    if r.x is None:
        return r.message
    z=np.rint(r.x).astype(int)
    assert np.all(M@z>=lo) and np.all(M@z<=sizes) and U@z==4**(d-1)
    return (int(W@z), round(-r.mip_dual_bound,5),r.status)
for n,d in [(10,3),(9,4)]:
    for k in range(n+1):
        print((n,d,k),orbit_integer_search(n,d,k),flush=True)
```
