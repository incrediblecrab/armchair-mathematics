```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "1"

import numpy as np
from scipy import sparse
from scipy.linalg import cholesky
from scipy.special import zeta
from scipy.sparse.linalg import lsmr

b = 1 + 2*np.log(2)/(3*np.log(3))
t = np.ones(3)/np.sqrt(3)
E = np.array([[0, -2/np.sqrt(6)], [1/np.sqrt(2), 1/np.sqrt(6)],
              [-1/np.sqrt(2), 1/np.sqrt(6)]])
J = np.array([[0.,0.,0.], [1.,0.,0.], [0.,-1.,0.]])
h, k, K = E.T @ J @ t, E.T @ J.T @ t, E.T @ J @ E

def head(r):
    d = 3**r
    rows,cols,data = [],[],[]
    for j in range(r):
        n = 3**j
        for ell in range(j,r):
            step = 3**ell
            if step-n > 1074:
                break
            for z,sign in [(1,1),(2,-1)]:
                i = (np.arange(z*step,d,3*step,dtype=np.int32)[:,None]
                     + np.arange(n,dtype=np.int32)).ravel()
                rows.append(i)
                cols.append(i-n)
                data.append(np.full(i.size,(-1)**j*(1+j)**(-b)*sign*2.**(n-step)))
    return sparse.csr_matrix((np.concatenate(data),(np.concatenate(rows),np.concatenate(cols))),
                             shape=(d,d))

# Trial inputs have a free head vector x0 and two head vectors v_a multiplying
# the tail observables sum_{j>=r} s_j e_{a,j}/sigma, with s_j=(-1)^j c_j.
# Here e_{a,j} replaces t by column a of E in digit j. Truncating these sums
# gives actual cylinder inputs converging in norm. Retain the output through
# TWO excited digits: dropping the two-digit rows would underestimate residual.
for r in (3,4,5,6,7,8,9,10):
    L = head(r)
    d = L.shape[0]
    I = sparse.eye(d,format="csr")
    S2, S4 = zeta(2*b,r+1), zeta(4*b,r+1)
    S3 = (-1)**r * 2**(-3*b)*(zeta(3*b,(r+1)/2)-zeta(3*b,(r+2)/2))
    sig = np.sqrt(S2)
    a = S3/S2
    # Squared single-site term orthogonal to the common coefficient vector,
    # plus squared two-site terms, reduced to a two by two positive Gram.
    G = ((S4/S2-a*a)*(K.T @ K) +
         (S2-S4/S2)*(np.dot(h,h)*np.eye(2)+np.outer(h,h)))
    C = cholesky(G,lower=False)
    F = sparse.bmat([
        [L,           (sig*k[0])*I,   (sig*k[1])*I],
        [(sig*h[0])*I,L+(a*K[0,0])*I, (a*K[0,1])*I],
        [(sig*h[1])*I,(a*K[1,0])*I,   L+(a*K[1,1])*I],
        [None,        C[0,0]*I,        C[0,1]*I],
        [None,        None,            C[1,1]*I],
    ],format="csr")
    rhs = np.r_[np.ones(d),np.zeros(4*d)]
    sol = lsmr(F,rhs,atol=2e-10,btol=2e-10,maxiter=1800)
    x = sol[0]
    xn = np.linalg.norm(x)/np.sqrt(d)
    res = np.linalg.norm(F@x-rhs)/np.sqrt(d)
    # In operator norm the omitted head wraps and deep digit carries cost at
    # most (r+2)*2^(-2*3^(r-1)); this estimate applies also to non-cylinder x.
    carry = (r+2)*2.**(-2*3**(r-1))*xn
    print(f"r={r:2d} collective-tail trial: residual={res:.10f}  "
          f"carry allowance={carry:.3g}  ||x||={xn:.6f}  it={sol[2]}",flush=True)
```
