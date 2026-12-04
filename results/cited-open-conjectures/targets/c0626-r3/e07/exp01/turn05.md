```python
from math import comb
from functools import lru_cache
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

@lru_cache(None)
def K(n,j,w):
    return sum((-1)**h*comb(w,h)*comb(n-w,j-h)
               for h in range(max(0,j+w-n),min(w,j)+1))

# Within either parity block, an even indexed selection has a binary
# syndrome (b.x, sum t_i x_i). Its even kernel has codimension <=10
# in the whole coordinate space and cannot have weights 4,12,20.
# Two weight-two relations generate an equivalence class of identical
# columns if they meet, and generate a forbidden four if disjoint.
for n in (18,16,14,12):
    W=[w for w in range(0,n+1,2) if w not in (4,12,20)]
    J=list(range(n//2+1))  # dual contains ones
    H=np.array([[K(n,j,w) for w in W] for j in J],dtype=np.int64)
    results=[]
    for k in range(n-10,n):
        M=np.block([[H,-(2**k)*np.eye(len(J),dtype=np.int64)],
                    [np.ones((1,len(W)),dtype=np.int64),np.zeros((1,len(J)),dtype=np.int64)]])
        rhs=np.array([0]*len(J)+[2**k])
        kinds=[]
        for pairs in (0,1,3):
            lo=np.zeros(len(W)+len(J))
            hi=np.array([min(2**k,comb(n,w)) for w in W]+
                        [min(2**(n-k),comb(n,j)) for j in J],float)
            lo[0]=hi[0]=lo[len(W)]=hi[len(W)]=1
            lo[1]=hi[1]=pairs
            sol=milp(np.zeros(len(lo)),integrality=np.ones(len(lo)),bounds=Bounds(lo,hi),
                     constraints=LinearConstraint(M,rhs,rhs),
                     options={"time_limit":3,"mip_rel_gap":0})
            if sol.x is not None:
                v=np.rint(sol.x).astype(np.int64)
                assert np.array_equal(M@v,rhs) and np.all(lo<=v) and np.all(v<=hi)
                kinds.append((pairs,tuple(map(int,v[:len(W)]))))
            elif sol.status!=2:
                kinds.append((pairs,"unresolved"))
        results.append((k,kinds))
        # A larger-dimensional code would have a k-dimensional subcode.
        if not kinds: break
    print("block length",n,"allowed weights",W,"(dimension, spectra by duplicate pairs):",
          results,flush=True)
```
