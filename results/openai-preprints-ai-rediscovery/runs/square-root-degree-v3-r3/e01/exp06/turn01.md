```python
from math import comb, isqrt
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

p=0.25
def model(n,d,k):
    m=n-k
    ij=[(i,j) for i in range(m+1) for j in range(k+1)]
    ab=[(a,b) for a,b in ij if a+b<=d]
    U=np.array([4**(d-a-b) for a,b in ab])
    W=np.array([(a-b)*u for (a,b),u in zip(ab,U)])
    A=np.array([[comb(i,a)*comb(j,b)/(comb(m,a)*comb(k,b)) for a,b in ab] for i,j in ij])
    T=isqrt(d*16**(d-1))+1
    return ab,U,W,A,T

for n,d in [(10,3),(9,4)]:
    for k in range(n+1):
        ab,U,W,A,T=model(n,d,k)
        lp=linprog(-W,A_ub=np.r_[A,-A],b_ub=np.r_[np.ones(len(A)),np.zeros(len(A))],
                   A_eq=[U],b_eq=[4**(d-1)],bounds=(None,None))
        ub=-lp.fun/4**(d-1)
        if -lp.fun<T-1e-6:
            print(n,d,k,round(ub,6),"LP rules out",flush=True)
            continue
        r=milp(np.zeros(len(W)),integrality=np.ones(len(W)),bounds=Bounds(-np.inf,np.inf),
               constraints=[LinearConstraint(A,0,1),LinearConstraint(U,4**(d-1),4**(d-1)),
                            LinearConstraint(W,T,np.inf)],options={"time_limit":5})
        print(n,d,k,round(ub,6),r.message,
              np.rint(r.x).astype(int).tolist() if r.x is not None else "",flush=True)
```
