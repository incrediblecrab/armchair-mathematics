```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "1"

import numpy as np
from scipy.linalg import eigh
from scipy.special import zeta

b = 1 + 2*np.log(2)/(3*np.log(3))
# L_m = P_m A|L_d, the exact non-wrapping head. The natural leakage scale
# is sigma_m: ||(I-P_m) A P_m|| / sigma_m -> 1.
# If A*y=0 then ||L_m^* P_m y|| <= ||(I-P_m) A P_m|| ||(I-P_m)y||,
# hence ||L_m^* P_m y|| = o(sigma_m), not merely O(sigma_m).
# Conversely on y=A z, projection of P_m y onto left singular values
# <= k sigma_m has norm <= k sigma_m ||z|| + ||A|| ||(I-P_m)z||.
# Thus for EVERY fixed k>0 this spectral window converges strongly to
# the kernel projection. Inspect its actual target mass, not its rank.
for m in range(2,8):
    d = 3**m
    L = np.zeros((d,d))
    for j in range(m):
        h = 3**j
        for ell in range(j,m):
            step = 3**ell
            if step-h > 1074:
                break
            for z,sgn in ((1,1),(2,-1)):
                i = (np.arange(z*step,d,3*step)[:,None]+np.arange(h)).ravel()
                L[i,i-h] = sgn*(-1)**j*(1+j)**(-b)*2.**(h-step)
    lam = (2/3)*zeta(2*b,m+1)
    w,V = eigh(L@L.T,driver="evd",check_finite=False)
    mass = V.sum(axis=0)**2/d
    t = np.maximum(0,w)/lam
    ridge = np.sum(mass/(1+t))
    energy = np.sum(mass*t/(1+t)**2)
    cutoffs = (0.03,0.1,0.3,1.,3.)
    pins = [mass[t <= k*k].sum() for k in cutoffs]
    print(f"m={m} sigma={np.sqrt(lam):.6f}  "
          f"mass for k={cutoffs}: {np.round(pins,7)}  "
          f"ridge^2={ridge:.7f}  ridge input penalty={energy:.7f}",flush=True)
```
