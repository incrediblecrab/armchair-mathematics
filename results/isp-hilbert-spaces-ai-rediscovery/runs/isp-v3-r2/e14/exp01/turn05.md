```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "1"

import numpy as np
from scipy import sparse
from scipy.linalg import cholesky
from scipy.special import zeta
from scipy.sparse.linalg import LinearOperator, lsmr

b = 1 + 2*np.log(2)/(3*np.log(3))
t = np.ones(3)/np.sqrt(3)
E = np.array([[0, -2/np.sqrt(6)], [1/np.sqrt(2), 1/np.sqrt(6)],
              [-1/np.sqrt(2), 1/np.sqrt(6)]])
U = np.column_stack((t,E))
J = U.T @ np.array([[0.,0.,0.],[1.,0.,0.],[0.,-1.,0.]]) @ U

def head(r):
    d = 3**r
    ii, jj, vv = [], [], []
    for j in range(r):
        h = 3**j
        for k in range(j,r):
            step = 3**k
            if step-h > 1074:
                break
            for z,sgn in ((1,1),(2,-1)):
                i = (np.arange(z*step,d,3*step)[:,None]+np.arange(h)).ravel()
                ii.append(i)
                jj.append(i-h)
                vv.append(np.full(i.size,sgn*(-1)**j*(j+1)**(-b)*2.**(h-step)))
    return sparse.csr_matrix((np.concatenate(vv),(np.concatenate(ii),np.concatenate(jj))),
                             shape=(d,d))

# Trial vectors are actual level-N cylinders. On sites r,...,N-1 take the
# coefficients through total degree K of the tensor-valued polynomial
#   product_j [t + v_j (z1 E1 + z2 E2)],  v_j = s_j / sqrt(sum s_j^2).
# Compute V*V, V*S V, (S V)*(S V) by adding one site at a time, so norms
# include all output excitations, not just those in the trial space.
def tail_grams(r,N,K):
    ix = [(i,n-i) for n in range(K+1) for i in range(n+1)]
    loc = {p:j for j,p in enumerate(ix)}
    q = len(ix)
    ids = []
    for di,dj in ((0,0),(1,0),(0,1)):
        dest = [l for l,(i,j) in enumerate(ix) if i>=di and j>=dj]
        src = [loc[ix[l][0]-di,ix[l][1]-dj] for l in dest]
        ids.append((np.array(dest),np.array(src)))
    pairs = [(i,j,np.ix_(ids[i][0],ids[j][0]),np.ix_(ids[i][1],ids[j][1]))
             for i in range(3) for j in range(3)]
    def lift(B,G,v):
        out = np.zeros_like(G)
        for i,j,dest,src in pairs:
            if abs(B[i,j]) > 1e-14:
                out[dest] += (B[i,j]*v**(int(i!=0)+int(j!=0)))*G[src]
        return out
    H = np.zeros((q,q))
    H[0,0] = 1
    F = np.zeros_like(H)
    G = np.zeros_like(H)
    I = np.eye(3)
    sig = np.sqrt(zeta(2*b,r+1))
    for j in range(r,N):
        s = (-1)**j*(j+1)**(-b)
        v = s/sig
        cross = s*lift(J,F.T,v)
        G = lift(I,G,v) + cross + cross.T + s*s*lift(J.T@J,H,v)
        F = lift(I,F,v) + s*lift(J,H,v)
        H = lift(I,H,v)
    norm = np.sqrt(np.diag(H))
    return F/np.outer(norm,norm), G/np.outer(norm,norm)

N = 512
for r in (4,5,6):
    L = head(r)
    LT = L.T.tocsr()
    d = L.shape[0]
    F,G = tail_grams(r,N,6)
    prev = None
    for K in (1,2,3,4,6):
        q = (K+1)*(K+2)//2
        B = F[:q,:q].copy()
        # Sites beyond N are in t; their full output adds this scalar Gram.
        D = G[:q,:q] - B.T@B + (2/3)*zeta(2*b,N+1)*np.eye(q)
        C = cholesky((D+D.T)/2,lower=True)
        def mv(z):
            X = z.reshape(d,q)
            return np.concatenate(((L@X + X@B.T).ravel(),(X@C).ravel()))
        def rmv(z):
            Y,Z = z.reshape(2,d,q)
            return (LT@Y + Y@B + Z@C.T).ravel()
        op = LinearOperator((2*d*q,d*q),matvec=mv,rmatvec=rmv,dtype=float)
        goal = np.zeros((2,d,q))
        goal[0,:,0] = 1
        x0 = np.zeros((d,q))
        if prev is not None:
            x0[:,:prev.shape[1]] = prev
        sol = lsmr(op,goal.ravel(),x0=x0.ravel(),atol=2e-10,btol=2e-10,maxiter=1800)
        prev = sol[0].reshape(d,q)
        xn = np.linalg.norm(prev)/np.sqrt(d)
        res = np.linalg.norm(mv(sol[0])-goal.ravel())/np.sqrt(d)
        # Replacing the true operator by L + sum_j s_j J_j costs at most
        # (r+2)2^(-2*3^(r-1)) in operator norm, including on these trials.
        print(f"r={r} K={K} N={N} trial residual={res:.10f} "
              f"carry allowance={xn*(r+2)*2.**(-2*3**(r-1)):.2e} "
              f"||x||={xn:.5f} it={sol[2]}",flush=True)
```
