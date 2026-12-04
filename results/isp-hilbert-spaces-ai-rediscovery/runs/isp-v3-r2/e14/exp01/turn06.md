```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from scipy import sparse
from scipy.special import zeta
from scipy.sparse.linalg import LinearOperator, lsmr

b = 1 + 2*np.log(2)/(3*np.log(3))
J = np.array([[0.,0.,0.],[1.,0.,0.],[0.,-1.,0.]])
t = np.ones(3)/np.sqrt(3)

def head(r):
    d = 3**r
    ii, jj, vv = [], [], []
    for j in range(r):
        h = 3**j
        for k in range(j,r):
            u = 3**k
            if u-h > 1074:
                break
            for z,sgn in ((1,1),(2,-1)):
                i = (np.arange(z*u,d,3*u)[:,None]+np.arange(h)).ravel()
                ii.append(i)
                jj.append(i-h)
                vv.append(np.full(i.size,sgn*(-1)**j*(j+1)**(-b)*2.**(h-u)))
    return sparse.csr_matrix((np.concatenate(vv),(np.concatenate(ii),np.concatenate(jj))),
                             shape=(d,d))

# Each trial is a genuine product cylinder, with j-th tail factor
# exp((s_j/sigma)(z J* - conj(z) J)) t. Unlike a fixed-degree
# collective polynomial this permits all excitation orders, and the
# nonlinear single-site responses distinguish sites of different weights.
def grams(r,N,z):
    q = len(z)
    sig = np.sqrt(zeta(2*b,r+1))
    M = z[:,None,None]*J.T - z.conj()[:,None,None]*J
    mt = M@t
    mmt = (M@mt[:,:,None])[:,:,0]
    H = np.ones((q,q),dtype=complex)
    F = np.zeros_like(H)
    G = np.zeros_like(H)
    for j in range(r,N):
        s = (-1)**j*(j+1)**(-b)
        v = s/sig
        angle = np.sqrt(2)*abs(z)*v
        u = (t + (v*np.sinc(angle/np.pi))[:,None]*mt +
             (0.5*v*v*np.sinc(angle/(2*np.pi))**2)[:,None]*mmt)
        Ju = u@J.T
        O = u.conj()@u.T
        P = u.conj()@Ju.T
        Q = Ju.conj()@Ju.T
        cross = F.conj().T*P
        G = G*O + s*(cross+cross.conj().T) + s*s*H*Q
        F = F*O + s*H*P
        H = H*O
    # The unexcited sites j >= N are orthogonal output, not dropped rows.
    G += (2/3)*zeta(2*b,N+1)*H
    return H,F,G

def herm(A):
    return (A+A.conj().T)/2

N = 384
for r in (4,5,6):
    L = head(r)
    LT = L.T.tocsr()
    d = L.shape[0]
    for rings in (2,4):
        z = np.array([0j]+[radius*np.exp(2j*np.pi*k/n)
                for radius,n in [(0.55,8),(1.4,12),(2.6,16),(4.1,20)][:rings]
                for k in range(n)])
        H,F,G = grams(r,N,z)
        ev,V = np.linalg.eigh(herm(H))
        keep = ev > 1e-10*ev[-1]
        U = V[:,keep]/np.sqrt(ev[keep])
        B = U.conj().T@F@U
        K = herm(U.conj().T@G@U)
        lam,W = np.linalg.eigh(herm(K-B.conj().T@B))
        assert lam[0] > 0, lam[0]
        C = np.sqrt(lam)[:,None]*W.conj().T
        p = U.conj().T@H[:,0]
        q = len(p)
        def mv(x):
            X = x.reshape(d,q)
            return np.r_[(L@X+X@B.T).ravel(),(X@C.T).ravel()]
        def rmv(y):
            Y,Z = y.reshape(2,d,q)
            return (LT@Y + Y@B.conj() + Z@C.conj()).ravel()
        op = LinearOperator((2*d*q,d*q),matvec=mv,rmatvec=rmv,dtype=complex)
        target = np.zeros((2,d,q),complex)
        target[0] = p
        sol = lsmr(op,target.ravel(),atol=2e-9,btol=2e-9,maxiter=1500)
        X = sol[0].reshape(d,q)@U.T
        LX = L@X
        # Independently evaluate the original, unwhitened full residual.
        def av_dot(Y,Z):
            return np.vdot(Y,Z).real/d
        x2 = av_dot(X,X@H.T)
        err2 = (1 - 2*np.mean(LX@H[0,:] + X@F[0,:]).real +
                av_dot(LX,LX@H.T) + 2*av_dot(LX,X@F.T) + av_dot(X,X@G.T))
        carry = np.sqrt(x2)*(r+2)*2.**(-2*3**(r-1))
        print(f"r={r} N={N} rings={rings} dim={q} "
              f"full trial residual={np.sqrt(err2):.10f} carry<={carry:.2e} "
              f"||x||={np.sqrt(x2):.5f} it={sol[2]}",flush=True)
```
