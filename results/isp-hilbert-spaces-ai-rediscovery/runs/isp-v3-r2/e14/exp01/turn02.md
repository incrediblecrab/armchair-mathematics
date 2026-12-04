```python
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import LinearOperator, cg
from scipy.special import zeta
from threadpoolctl import threadpool_limits

# At m >= 8 the wrap is negligible, but retain an analytic error allowance.
# Compare the full optimum with the ridge problem for the non-wrapping head L.
b = 1 + 2*np.log(2)/(3*np.log(3))
def head(m):
    d = 3**m
    rows, cols, vals = [], [], []
    for j in range(m):
        h = 3**j
        for k in range(j,m):
            exponent = 3**k-h
            if exponent > 1074:
                break
            step = 3**k
            for digit,sgn in [(1,1),(2,-1)]:
                starts = np.arange(digit*step,d,3*step)
                i = (starts[:,None]+np.arange(h)).ravel()
                rows.append(i)
                cols.append(i-h)
                vals.append(np.full(len(i),sgn*(-1)**j*(1+j)**(-b)*2.**(-exponent)))
    return sparse.csr_matrix((np.concatenate(vals),
        (np.concatenate(rows),np.concatenate(cols))),shape=(d,d))

with threadpool_limits(limits=1):
    for m in (8,9,10,11):
        L = head(m)
        LT = L.T.tocsr()
        d = L.shape[0]
        lam = (2/3)*zeta(2*b,m+1)
        rhs = LT @ np.ones(d)
        G = LinearOperator((d,d),matvec=lambda x: LT @ (L @ x)+lam*x)
        its = [0]
        def count(x):
            its[0] += 1
        x,info = cg(G,rhs,rtol=3e-10,atol=0.,maxiter=1600,callback=count)
        r = 1-L@x
        up2 = (r@r+lam*(x@x))/d
        g = rhs-G@x
        # The exact ridge minimum is within ||g||^2/(d*lam) of up2.
        lo2 = up2-(g@g)/(d*lam)
        # Compare actual tail map with sum of independent leading digit signs
        # (norm discrepancy <= sum_{j<m} c_j*a_m/a_j
        #                      + sum_{j>=m} c_j*a_(j+1)/a_j).
        # For both sums together <= (m+2)2^(-2*3^(m-1)).
        # Relative perturbation of the augmented LS norm is at most this
        # divided by sqrt(lam), in particular < 1e-100 for these m.
        print(f"m={m:2d} eps≈{np.sqrt(up2):.10f}  "
              f"ridge stationarity width={max(0.,np.sqrt(up2)-np.sqrt(lo2)):.2e}  "
              f"eps²/lambda={up2/lam:.6f}  ||x||={np.linalg.norm(x)/np.sqrt(d):.6f}  "
              f"ridge log-slope={lam*(x@x)/(d*up2):.5f}  it={its[0]} info={info}",
              flush=True)
```
