```python
from math import gcd
import numpy as np
from sympy import Matrix

P = 65537

def profile(M):
    B = np.asarray(M % P, dtype=np.int64)
    ids = np.arange(len(B))
    R, J = [], []
    for j in range(B.shape[1]):
        k = len(R)
        nz = np.flatnonzero(B[k:, j])
        if not len(nz):
            continue
        i = k + int(nz[0])
        B[[k,i]] = B[[i,k]]
        ids[[k,i]] = ids[[i,k]]
        R.append(int(ids[k]))
        J.append(j)
        f = B[k+1:,j:j+1] * pow(int(B[k,j]), -1, P) % P
        B[k+1:,j:] = (B[k+1:,j:] - f*B[k,j:]) % P
    return R, J

def matmul(X, Y):
    bound = X.shape[1] * int(np.abs(X).max()) * int(np.abs(Y).max())
    typ = np.int64 if bound < 2**63 else object
    return X.astype(typ, copy=False) @ Y.astype(typ, copy=False)

def ints(D):
    return np.array([[int(x) for x in row] for row in D.to_list()], dtype=object)

def primitive(v):
    g = gcd(*v)
    return v // g if g > 1 else v

def insert(v, basis):
    v = primitive(np.asarray(v, dtype=object))
    for p in sorted(basis):
        if v[p]:
            b = basis[p]
            a, d = v[p], b[p]
            g = gcd(a,d)
            v = primitive((d//g)*v - (a//g)*b)
    nz = np.flatnonzero(v)
    if len(nz):
        p = int(nz[0])
        if v[p] < 0:
            v = -v
        basis[p] = v
        return v

def moved_rank(M):
    R, J = profile(M)
    if not R:
        assert not np.any(M)
    elif len(J) < M.shape[1]:
        K = ints(Matrix(M[R,:].tolist()).to_DM().nullspace())
        assert K.shape[0] == M.shape[1]-len(J) and not np.any(matmul(M,K.T))
    return len(J)

for mask,path in [(1,"/tmp/s7-322-1-4473p7q3.npz"),
                  (3,"/tmp/s7-322-3-7v32xzya.npz")]:
    with np.load(path) as data:
        A, E = data["A"], data["E"]
    n = A.shape[1]
    R,J = profile(A)
    F = sorted(set(range(n))-set(J))
    B = Matrix(A[np.ix_(R,J)].tolist()).to_DM()
    rhs = Matrix(np.column_stack((E[R,:],A[np.ix_(R,F)])).tolist()).to_DM()
    N,h = B.solve_den(rhs, method="rref")
    N,h = ints(N),int(h)
    g = gcd(h,*N.flat) * (1 if h>0 else -1)
    N,h = N//g,h//g
    U = N[:,:n]
    V = np.zeros((n,len(F)), dtype=object)
    V[J,:] = -N[:,n:]
    V[F,:] = h*np.eye(len(F),dtype=object)
    assert not np.any(matmul(A,V))
    moved = moved_rank(matmul(E,V))
    print("mask",mask,"pivot rank",len(J),"classical nullity",len(F),
          "rank_Q(E on ker A)",moved,"common solve denominator",h,flush=True)

    # hT has rows U on J, and zero rows elsewhere. Compute the smallest
    # T-invariant rational space containing V, using primitive integer vectors.
    basis, growth = {}, []
    current = V.T
    while True:
        fresh = []
        for v in current:
            b = insert(v,basis)
            if b is not None:
                fresh.append(b)
        if not fresh:
            break
        growth.append(len(fresh))
        W = np.column_stack(fresh)
        current = np.zeros((n,len(fresh)),dtype=object)
        current[J,:] = matmul(U,W)
        current = current.T

    W = np.column_stack(list(basis.values()))
    residual = h*E.astype(object) - matmul(A[:,J],U)
    Z = matmul(residual,W)
    print("mask",mask,"Krylov dimension increments",growth,
          "closure dimension",W.shape[1],"residual shape",Z.shape,
          "nonzero entries of h(E-AT) on closure",np.count_nonzero(Z),flush=True)
    if not np.any(Z):
        print("certified rank over Q(q)",len(J),"formal nullity",len(F),
              "via (I+qT)^(-1)V",flush=True)
    else:
        i,j = np.argwhere(Z!=0)[0]
        print("first nonzero residual",int(i),int(j),int(Z[i,j]),flush=True)
```
