```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import isqrt
from scipy import sparse
from scipy.sparse.linalg import LinearOperator, cg

# A uniform lower bound with EVERY digit outside a prescribed gap free.
# Write A0 = L_h + sum_{j>=h} s_j J_j, with ||A-A0|| <= eta.
# For inputs constant on the gap digits, let a²=(2/3)sum_gap c_j²,
# v²=(2/3)sum_active c_j², sigma²=a²+v². The gap contributes EXACTLY
# a²||x||² orthogonally to the entire output from all other digits.
# Split x = x0 + x1 by averaging over the active digits. The averaged
# active-tail image of x1 has norm <= v||x1||, since ||S_active* t||=v.
# Completing the square gives
#   ||1-A0 x||² >= a²||x0||² + a²/sigma² ||1-L_h x0||².
# Also ||1-A0 x|| >= a||x||, so the true residual is at least
# (a-eta)/sigma times the head ridge optimum at penalty sigma².
# In particular this lower bound does not restrict the degree, norm,
# rank, or number of active digits of a competing input.

getcontext().prec = 70
b = 1 + 2*D(2).ln()/(3*D(3).ln())
Q, N, mesh = 2**42, 3125, 10**10
# Correct rounding of Decimal ln/exp at 70 digits makes their total
# propagated error < 1e-64 here; a full grid unit encloses each c_j.
u = [int((Q*(-b*D(j+1).ln()).exp()).to_integral_value()) for j in range(N)]
tail = F(10,27*5**9)  # (2/3) sum_{j>=N} (j+1)^(-2b), upper by integration
def rootlo(x):
    return F(isqrt((x.numerator*mesh**2)//x.denominator),mesh)
def roothi(x):
    y = rootlo(x)
    return y if y*y == x else y+F(1,mesh)
def showlo(x):
    n = (x.numerator*10**7)//x.denominator
    return f"{n//10**7}.{n%10**7:07d}"

for h in range(9):
    d = 3**h
    sigma2lo = F(2*sum((z-1)**2 for z in u[h:]),3*Q**2)
    sigma2hi = F(2*sum((z+1)**2 for z in u[h:]),3*Q**2) + tail
    # Rational nonwrapping head. All its entries have denominator dividing hd.
    emax = max(0,3**max(h-1,0)-1)
    hd = Q * 2**emax
    rows,cols,data,entries = [],[],[],[]
    for j in range(h):
        n = 3**j
        for ell in range(j,h):
            step = 3**ell
            for z,sgn in ((1,1),(2,-1)):
                i = (np.arange(z*step,d,3*step)[:,None]+np.arange(n)).ravel()
                val = (-1)**j*sgn*u[j]*2**(emax+n-step)
                rows.extend(i)
                cols.extend(i-n)
                data.extend([float(F(val,hd))]*len(i))
                entries.append((i,n,val))
    L = sparse.csr_matrix((data,(rows,cols)),shape=(d,d))
    LT = L.T.tocsr()
    lam = float(sigma2lo)
    op = LinearOperator((d,d),matvec=lambda y: y+(L@(LT@y))/lam,dtype=float)
    y,info = cg(op,np.ones(d),rtol=1e-11,maxiter=1800)
    # Floating point only selects a dual witness. Its ridge bound below
    # is rational: |<1,y>|²/(||y||²+||L*y||²/sigma²).
    Y = np.rint(y*2**34).astype(np.int64).astype(object)
    Z = np.zeros(d,dtype=object)
    for i,n,val in entries:
        Z[i-n] += val*Y[i]
    ridge2lo = F(int(sum(Y))**2,d)/(int(Y@Y)+F(int(Z@Z),hd**2)/sigma2lo)
    eta = (F(h,Q) + sum(F(u[j]+1,Q*2**(d-3**j)) for j in range(h))
           + F(u[h]+1,Q*2**(2*d)) + F(2,2**(6*d)))
    def bound(end):
        a2lo = F(2*sum((z-1)**2 for z in u[h:end]),3*Q**2)
        return max(F(0),rootlo(a2lo)-eta)*rootlo(ridge2lo)/roothi(sigma2hi)
    end = max(h+2,2*h)
    one,band = bound(h+1),bound(end)
    print(f"h={h}  silent digit {h}: full residual >= {showlo(one)};  "
          f"silent digits [{h},{end}): >= {showlo(band)};  "
          f"single digit alone excludes certified 0.23392826: {one>F(23392826,10**8)}")
```
