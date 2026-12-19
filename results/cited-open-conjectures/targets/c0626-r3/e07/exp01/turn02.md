```python
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix, hstack, diags, vstack

def K(n,k,r):
    return sum((-1)**h*comb(r,h)*comb(n-r,k-h)
               for h in range(max(0,k+r-n),min(k,r)+1))

for m in (6,8,10,12):
    n,d=24-m,(m//2)%2
    P=[(i,j,z) for i in range(m+1) for j in range(n+1) for z in range(2)
       if (i,j,z)<=(m-i,n-j,z^d)]
    R=[(r,s,u) for r in range(m+1) for s in range(n+1) for u in range(2)
       if not (r+s+d*u)%2]
    H=np.array([[K(m,i,r)*K(n,j,s)*(-1)**(z*u) for r,s,u in R]
                for i,j,z in P],dtype=np.int64)
    pc=np.array([comb(m,i)*comb(n,j) for i,j,z in P],dtype=np.int64)
    rc=np.array([comb(m,r)*comb(n,s) for r,s,u in R],dtype=np.int64)
    lo=np.zeros(len(R)+len(P))
    hi=np.r_[np.minimum(rc,256),np.minimum(pc,65536)].astype(float)
    lo[0]=hi[0]=1
    for p,(i,j,z) in enumerate(P,len(R)):
        if (i,j,z)==(0,0,0): lo[p]=hi[p]=1
        if (i,j,z)==(0,0,1) or (i+j in (4,12,20) and not i%2 and z==(i//2)%2):
            hi[p]=0
    M=hstack([csc_matrix(H),-512*diags(np.ones(len(P)))],format="csc")
    # Include the two exact dual-coset totals explicitly to help presolve.
    extra=np.zeros((2,len(hi)))
    for k,(_,_,u) in enumerate(R): extra[u,k]=1
    M=vstack([M,csc_matrix(extra)],format="csc")
    rhs=np.r_[np.zeros(len(P)),256,256]
    t=monotonic()
    res=milp(np.zeros(len(hi)),integrality=np.ones(len(hi)),bounds=Bounds(lo,hi),
             constraints=LinearConstraint(M,rhs,rhs),
             options={"time_limit":28,"mip_rel_gap":0.0})
    print(m,res.message,round(monotonic()-t,1),flush=True)
    if res.x is not None:
        v=np.rint(res.x).astype(np.int64)
        assert np.all(v>=lo) and np.all(v<=hi)
        assert np.array_equal(H@v[:len(R)],512*v[len(R):])
        assert all(sum(int(v[k]) for k,r in enumerate(R) if r[2]==u)==256 for u in (0,1))
        print("EXACT feasible dual:",[(r,int(x)) for r,x in zip(R,v) if x],flush=True)
```
