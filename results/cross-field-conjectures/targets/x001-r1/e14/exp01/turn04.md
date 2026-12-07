```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import itertools as it
from collections import Counter
import numpy as np
import sympy as sp
from scipy.linalg import qr, eigh

sign = np.array([(1,)+q for q in it.product((-1,1),repeat=5)],int)
reps = [
 (18, [[2,1,0,2,0,1],[0,2,1,1,2,0],[1,0,2,0,1,2],
       [2,0,1,0,-2,-1],[1,2,0,-1,0,-2],[0,1,2,-2,-1,0]]),
 (10, [[2,0,0,1,0,1],[0,1,1,1,1,0],[0,0,1,0,0,1],
       [1,0,1,0,-1,-1],[1,1,0,-1,0,-1],[0,0,1,-1,0,0]]),
 (12, [[1,0,1,1,0,1],[1,1,0,1,1,0],[0,1,1,0,1,1],
       [0,1,1,0,-2,0],[1,0,1,0,0,-2],[1,1,0,-2,0,0]])]

g = np.zeros((6,6),int)
ii,jj = np.triu_indices(6,1)
g[ii,jj] = g[jj,ii] = np.arange(1,16)
i,j,y = np.indices((6,6,6)).reshape(3,-1)
a,b,h = [g[z[:,None],z] for z in (i,j,y)]
raw = (16*np.minimum(a,b)+np.maximum(a,b))*16+h
# For the party-averaged ansatz only, identify transpose-related monomials
# of bidegree at most (1,1). All genuine (2,*) coefficients must still vanish.
avgraw = np.where(np.minimum(a,b)==0,
                  16*np.minimum(np.maximum(a,b),h)+np.maximum(np.maximum(a,b),h),
                  raw)

ps = list(it.permutations(range(3)))
w = np.array([list(p)+[3+i for i in q] for p in ps for q in ps])
w = np.vstack((w,w[:,[3,4,5,0,1,2]]))

def make_basis(N,d):
    tight = abs(sign@N@sign.T)==d
    K = []
    for j,t in enumerate(sign):
        aa = sign[tight[:,j]]
        if not len(aa): continue
        # The maximizing Alice signs agree on supp(Nt) up to global sign.
        x = N@t
        assert np.sum(abs(x))==d
        U = np.vstack((np.sign(x),np.eye(6,dtype=int)[x==0]))
        K.extend(np.kron(np.kron(u,v),t) for u in U for v in U)
    K = np.array(K)
    allB = []
    for parity in (1,-1):
        L = []
        for i,j in it.combinations_with_replacement(range(6),2):
            if i==j and parity==-1: continue
            z = np.zeros((6,6),int)
            z[i,j] = 1
            z[j,i] = parity
            L.append(z.ravel())
        L = np.kron(np.array(L).T,np.eye(6,dtype=int))
        X = sp.polys.matrices.DomainMatrix.from_Matrix(sp.Matrix(K@L)).to_field()
        Y = X.nullspace().to_Matrix()
        Y = np.array([list(map(int,(sp.Matrix(row)*sp.ilcm(1,*(sp.denom(x) for x in row)))) )
                      for row in Y.tolist()],np.int64).T
        B = L@Y
        assert not (K@B).any()
        print("integer basis",B.shape[1],"max",abs(B).max(),
              "nonzeros/column",sorted(Counter(np.count_nonzero(B,axis=0)).items()),flush=True)
        allB.append(B)
    return allB

def test(d,N):
    N = np.array(N)
    avg = d==10
    if avg:
        for p in w:
            X = N[:,p]
            if not np.array_equal(abs(X),abs(X.T)): continue
            for s in sign:
                if np.array_equal(X*s,(X*s).T):
                    N = X*s
                    print("symmetric d10 column permutation/sign:",p.tolist(),s.tolist(),flush=True)
                    break
            else: continue
            break
        assert np.array_equal(N,N.T)
    rawbins = avgraw if avg else raw
    labs,bins = np.unique(rawbins,return_inverse=True)
    bins = bins.ravel()
    mult = np.bincount(bins)
    def coeff(A):
        return np.bincount(bins,weights=A.ravel(),minlength=len(mult))
    print("d",d,"distinct monomial constraints",len(labs),flush=True)
    BB = make_basis(N,d)
    V = [qr(B,mode="economic")[0] for B in BB]
    rhs = coeff(np.eye(216)/216 -
                np.kron(np.eye(6)/6,np.outer(N.ravel(),N.ravel())/(d*d)))

    def proj(X,positive):
        Y = np.zeros_like(X)
        ev = []
        for v in V:
            A = v.T@X@v
            e,U = eigh((A+A.T)/2,check_finite=False)
            ev.append(float(e[0]))
            if positive: e = np.maximum(e,0)
            w = v@U
            Y += (w*e)@w.T
        return Y,ev
    for positive in ([True] if avg else [False]):
        X = np.zeros((216,216))
        for step in range(3501):
            A = X + ((rhs-coeff(X))/mult)[bins].reshape(X.shape)
            P,ev = proj(2*A-X,positive)
            z = P-A
            X += z
            res = np.linalg.norm(z)
            if step in (100,600,2000,3500) or res<5e-12:
                print("PSD" if positive else "linear only",step,"distance",float(res),
                      "min eigenvalues",ev,"coefficient residual",max(abs(coeff(P)-rhs)),flush=True)
            if res<5e-12: break
for d,N in reps:
    test(d,N)
```
