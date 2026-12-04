```python
from math import comb, ceil
from fractions import Fraction as Q
import hashlib
import numpy as np
from scipy.optimize import linprog

def K(n, k, r):
    return sum((-1)**h * comb(r, h) * comb(n-r, k-h)
               for h in range(max(0, k+r-n), min(k, r)+1))

for m in range(0, 13, 2):
    n, d = 24-m, (m//2) % 2
    P = [(i,j,z) for i in range(m+1) for j in range(n+1) for z in range(2)
         if (0,0,0) != (i,j,z) <= (m-i,n-j,z^d)]
    R = [(r,s,u) for r in range(m+1) for s in range(n+1) for u in range(2)
         if (r,s,u) != (0,0,0) and (r+s+d*u) % 2 == 0]
    eq = np.array([(i,j,z) == (0,0,1) or
                   (i+j in (4,12,20) and i % 2 == 0 and z == (i//2) % 2)
                   for i,j,z in P])
    H = [[K(m,i,r)*K(n,j,s)*(-1)**(z*u) for r,s,u in R] for i,j,z in P]
    denom = [comb(m,i)*comb(n,j) for i,j,z in P]
    F = np.asarray(H, dtype=float) / np.array(denom)[:,None]
    caps = [comb(m,r)*comb(n,s) for r,s,u in R]
    # Minimize dual size. The omitted zero dual word contributes one to
    # every normalized transform and is added back into the objective.
    sol = linprog(np.ones(len(R)), A_eq=F[eq], b_eq=-np.ones(eq.sum()),
                  A_ub=-F[~eq], b_ub=np.ones((~eq).sum()),
                  bounds=[(0,c) for c in caps], method="highs-ds")
    if not sol.success:
        print(m, sol.message, flush=True)
        continue
    a = np.empty(len(P))
    a[eq] = sol.eqlin.marginals
    a[~eq] = -sol.ineqlin.marginals
    a = [Q(round(float(x)*10**12), 10**12) for x in a]
    assert all(v >= 0 for v,e in zip(a,eq) if not e)
    nz = [p for p,v in enumerate(a) if v]
    # Certified by weak duality, including the upper-bound penalties;
    # rounding multipliers cannot create a false exclusion.
    lb = 1-sum(a)
    for k,c in enumerate(caps):
        slack = 1-sum(a[p]*Q(H[p][k],denom[p]) for p in nz)
        lb += c*min(0,slack)
    key = repr([(P[p],str(a[p])) for p in nz]).encode()
    print(f"|A|={m}: LP={1+sol.fun:.8f}, exact integer lower bound={ceil(lb)}, "
          f"required=512, multipliers={len(nz)}, "
          f"sha256={hashlib.sha256(key).hexdigest()[:16]}", flush=True)
```
