```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[var] = "1"

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import LinearOperator, cg
from scipy.special import zeta

b = 1 + 2*np.log(2)/(3*np.log(3))

def head(m):
    d = 3**m
    rows, cols, vals = [], [], []
    for j in range(m):
        h = 3**j
        for k in range(j, m):
            step = 3**k
            if step-h > 1074:
                break
            for digit, sign in ((1,1), (2,-1)):
                starts = np.arange(digit*step, d, 3*step, dtype=np.int32)
                i = (starts[:, None] + np.arange(h, dtype=np.int32)).ravel()
                rows.append(i)
                cols.append(i-h)
                vals.append(np.full(i.size, sign*(-1)**j*(1+j)**(-b)*2.**(h-step)))
    return sparse.csr_matrix((np.concatenate(vals),
        (np.concatenate(rows), np.concatenate(cols))), shape=(d,d))

prev = None
for m in (8,9,10,11):
    L = head(m)
    LT = L.T.tocsr()
    d = L.shape[0]
    lam = (2/3)*zeta(2*b, m+1)
    ones = np.ones(d)
    rhs = LT @ ones
    def normal(x):
        return LT @ (L @ x) + lam*x
    count = [0]
    def tick(x):
        count[0] += 1
    x, info = cg(LinearOperator((d,d), matvec=normal, dtype=float), rhs,
                 x0=None if prev is None else np.tile(prev,3),
                 rtol=3e-10, atol=0., maxiter=1200, callback=tick)
    prev = x
    r = ones-L@x
    x2 = x@x/d
    up2 = r@r/d + lam*x2
    g = rhs-normal(x)
    width2 = (g@g)/(d*lam)
    # Exact arithmetic: ridge minimum squared lies in [up2-width2,up2].
    # The true augmented map differs from the ridge model by at most
    # (m+2)*2^(-2*3^(m-1)) in operator norm (wraps plus tail digit errors).
    # Track the mean residual on each first-digit cylinder as well.
    print(f"m={m} eps≈{np.sqrt(up2):.10f}  ||x||≈{np.sqrt(x2):.6f}  "
          f"squared stationarity width≈{width2:.2e}  "
          f"ridge share={lam*x2/up2:.5f}  "
          f"first-digit means={np.round(r.reshape(-1,3).mean(axis=0),6)}  "
          f"it={count[0]} info={info}", flush=True)
    del L, LT, rhs, g, r, ones
```
