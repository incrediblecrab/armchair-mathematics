```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "1"

import numpy as np
from itertools import product
from scipy import sparse
from scipy.special import zeta
from scipy.sparse.linalg import LinearOperator, lsmr

# Use every noncommutative word of length <= K in the normalized tail S
# and S*, applied to the constant. These are level-N cylinder trials.
# Ordered-subword cumulants give their full residual Grams without sampling.
b = 1 + 2*np.log(2)/(3*np.log(3))
J = np.array([[0.,0.,0.],[1.,0.,0.],[0.,-1.,0.]])
t = np.ones(3)/np.sqrt(3)
Kmax, N = 5, 2048
nmax = 2*Kmax+2

def head(r):
    d = 3**r
    L = sparse.lil_matrix((d,d))
    for j in range(r):
        h = 3**j
        for ell in range(j,r):
            u = 3**ell
            if u-h > 1074:
                break
            for z,sgn in ((1,1),(2,-1)):
                i = (np.arange(z*u,d,3*u)[:,None]+np.arange(h)).ravel()
                L[i,i-h] = (-1)**j*sgn*(j+1)**(-b)*2.**(h-u)
    return L.tocsr()

# The mask chooses the block of a set partition that contains position 0.
# Disjoint tensor factors commute, but the order WITHIN each block is kept.
splits = [[] for _ in range(nmax+1)]
for n in range(2,nmax+1):
    for mask in range(1,2**n-1,2):
        k = mask.bit_count()
        if k == 1 or n-k == 1:
            continue  # all first moments and first cumulants vanish
        sh = tuple(2 if mask & (1<<j) else 1 for j in range(n))
        splits[n].append((k,sh,tuple(3-x for x in sh)))

raw = [np.array(1.)]
vec = t.reshape(1,3)
for n in range(1,nmax+1):
    vec = np.concatenate((vec@J.T, vec@J))
    raw.append((vec@t).reshape((2,)*n))
raw[1][:] = 0.
cum = [a.copy() for a in raw]
for n in range(2,nmax+1):
    for k,sh,other in splits[n]:
        cum[n] -= cum[k].reshape(sh)*raw[n-k].reshape(other)

def grams(r):
    j = np.arange(r,N)
    s = (-1.)**j*(1.+j)**(-b)
    sig = np.linalg.norm(s)
    v = s/sig
    mom = [np.array(1.),np.zeros(2)]
    for n in range(2,nmax+1):
        m = np.sum(v**n)*cum[n]
        for k,sh,other in splits[n]:
            m += tailcum[k].reshape(sh)*mom[n-k].reshape(other)
        mom.append(m)
        tailcum[n] = np.sum(v**n)*cum[n]
    words = [w for k in range(Kmax+1) for w in product((0,1),repeat=k)]
    def gram(mid):
        return np.array([[mom[len(u)+len(mid)+len(w)][
            tuple(1-i for i in reversed(u))+mid+w] for w in words] for u in words])
    H = gram(())
    F = sig*gram((0,))
    G = sig**2*gram((1,0))+(2/3)*zeta(2*b,N+1)*H
    return H,F,G

for r in (3,4,5):
    tailcum = {}
    H0,F0,G0 = grams(r)
    L = head(r)
    LT = L.T.tocsr()
    d = L.shape[0]
    for k in (2,3,4,5):
        n = 2**(k+1)-1
        H,F,G = [a[:n,:n] for a in (H0,F0,G0)]
        h,V = np.linalg.eigh((H+H.T)/2)
        keep = h > 2e-10*h[-1]
        U = V[:,keep]/np.sqrt(h[keep])
        B = U.T@F@U
        D = U.T@G@U-B.T@B
        lam,V = np.linalg.eigh((D+D.T)/2)
        assert lam[0] > 0, lam[0]
        C = np.sqrt(lam)[:,None]*V.T
        p = U.T@H[:,0]
        q = len(p)
        def mv(z):
            X = z.reshape(d,q)
            return np.r_[(L@X + X@B.T).ravel(),(X@C.T).ravel()]
        def rmv(z):
            Y,Z = z.reshape(2,d,q)
            return (LT@Y + Y@B + Z@C).ravel()
        goal = np.zeros((2,d,q))
        goal[0] = p
        op = LinearOperator((2*d*q,d*q),matvec=mv,rmatvec=rmv,dtype=float)
        sol = lsmr(op,goal.ravel(),atol=2e-9,btol=2e-9,maxiter=1800)
        coef = sol[0].reshape(d,q)@U.T
        Y = L@coef
        def dot(A,B):
            return np.vdot(A,B)/d
        xn = np.sqrt(dot(coef,coef@H.T))
        err2 = (1-2*np.mean(Y@H[0]+coef@F[0])+dot(Y,Y@H.T)
                +2*dot(Y,coef@F.T)+dot(coef,coef@G.T))
        carry = xn*(r+2)*2.**(-2*3**(r-1))
        print(f"r={r} N={N} word length={k} dim={q} "
              f"full trial residual={np.sqrt(err2):.10f} carry<={carry:.2e} "
              f"||x||={xn:.6f} iterations={sol[2]}",flush=True)
```
