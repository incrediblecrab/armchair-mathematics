```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import itertools as it
import numpy as np
from scipy.linalg import qr, eigh

sign = np.array([(1,)+q for q in it.product((-1,1), repeat=5)], dtype=int)
reps = [
 (18, [[2,1,0,2,0,1],[0,2,1,1,2,0],[1,0,2,0,1,2],
       [2,0,1,0,-2,-1],[1,2,0,-1,0,-2],[0,1,2,-2,-1,0]]),
 (10, [[2,0,0,1,0,1],[0,1,1,1,1,0],[0,0,1,0,0,1],
       [1,0,1,0,-1,-1],[1,1,0,-1,0,-1],[0,0,1,-1,0,0]]),
 (12, [[1,0,1,1,0,1],[1,1,0,1,1,0],[0,1,1,0,1,1],
       [0,1,1,0,-2,0],[1,0,1,0,0,-2],[1,1,0,-2,0,0]])]

# One bin per polynomial monomial. Entrywise summation gives precisely its
# coefficient after identifying the two copies of G and setting diagonals to 1.
g = np.zeros((6,6),int)
ii,jj = np.triu_indices(6,1)
g[ii,jj] = g[jj,ii] = np.arange(1,16)
i,j,y = np.indices((6,6,6)).reshape(3,-1)
a,b,h = [g[z[:,None],z] for z in (i,j,y)]
raw = (16*np.minimum(a,b)+np.maximum(a,b))*16+h
_,bins = np.unique(raw, return_inverse=True)
bins = bins.ravel()
mult = np.bincount(bins)
def coeff(X):
    return np.bincount(bins,weights=X.ravel(),minlength=len(mult))

# Decompose the Alice copy swap into orthogonal + and - blocks.
L = []
for parity in (1,-1):
    vec = []
    for a,b in it.combinations_with_replacement(range(6),2):
        if a==b and parity==-1: continue
        z = np.zeros((6,6))
        z[a,b] += 1
        z[b,a] += parity
        vec.append(z.ravel()/np.linalg.norm(z))
    L.append(np.kron(np.array(vec).T,np.eye(6)))

def test(d,N):
    N = np.array(N)
    val = sign@N@sign.T
    B = abs(val)==d
    assert abs(val).max()==d
    # Every tight rectangle with a fixed Bob sign t forces
    # span{a: |aNt|=d}^tensor2 x t into the kernel.
    zs = []
    for j,t in enumerate(sign):
        aa = sign[B[:,j]]
        if len(aa)==0: continue
        Q,R,_ = qr(aa.T,mode="economic",pivoting=True)
        U = Q[:,:np.count_nonzero(abs(R.diagonal())>1e-8)]
        zs.append(np.kron(np.kron(U,U),t[:,None]))
    K = np.column_stack(zs)
    V = []
    for Lp in L:
        Q,R,_ = qr(Lp.T@K,mode="full",pivoting=True)
        V.append(Lp@Q[:,np.count_nonzero(abs(R.diagonal())>1e-8):])
    # Start with an exact coefficient match in floating point, but not PSD.
    vec = N.ravel()/d
    S0 = np.eye(216)/216 - np.kron(np.eye(6)/6, np.outer(vec,vec))
    rhs = coeff(S0)
    def affine(X):
        return X + ((rhs-coeff(X))/mult)[bins].reshape(X.shape)
    def psd(X):
        result = np.zeros_like(X)
        blocks = []
        for v in V:
            A = v.T@X@v
            e,U = eigh((A+A.T)/2,check_finite=False)
            pos = e>0
            w = v@U[:,pos]
            result += (w*e[pos])@w.T
            blocks.append((int(pos.sum()),round(float(e[0]),9)))
        return result,blocks
    print("d",d,"remaining +/- dimensions",[v.shape[1] for v in V],flush=True)
    X = np.zeros_like(S0)
    delta = None
    for step in range(1201):
        A = affine(X)
        P,ev = psd(2*A-X)
        prev,delta = delta,P-A
        X += delta
        if step in (10,100,400,1200):
            print(step,"distance",float(np.linalg.norm(delta)),
                  "change",float(np.linalg.norm(delta-prev)),
                  "max coeff error",float(np.max(abs(coeff(P)-rhs))),
                  "PSD blocks (rank, smallest preprojection eigenvalue)",ev,flush=True)
        if np.linalg.norm(delta)<1e-11:
            print("numerical intersection at",step,ev,flush=True)
            break
    # Check whether the other mixed degree is equivalent by a relabeling.
    ps = list(it.permutations(range(3)))
    w = np.array([list(p)+[3+i for i in q] for p in ps for q in ps])
    w = np.vstack((w,w[:,[3,4,5,0,1,2]]))
    tr = np.any(np.all(abs(N)[w[:,None,:,None],w[None,:,None,:]]==abs(N.T),
                        axis=(2,3)))
    print("transpose in block-relabeling orbit:",bool(tr),flush=True)

for d,N in reps:
    test(d,N)
```
