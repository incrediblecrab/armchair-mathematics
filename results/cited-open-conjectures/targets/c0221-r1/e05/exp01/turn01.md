```python
from functools import lru_cache
from math import gcd, prod
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix as DM

p = 65537
res = (0, 0, 1, 2)

@lru_cache(None)
def comps(t):
    return [(a,b,c,t-a-b-c) for a in range(t+1)
            for b in range(t-a+1) for c in range(t-a-b+1)]

def labels(x, y, sign):
    return sorted(A for u in comps(x) for v in comps(y)
                  if all((a+b)%3 == r for a,b,r in zip(u,v,res))
                  for A in [tuple(zip(u,v))]
                  if A[0] < A[1] or (sign == 1 and A[0] == A[1]))

def pencil(sign):
    src = labels(6,6,sign)
    idx = {A:i for i,A in enumerate(src)}
    c, l, counts = {}, {}, []
    i = 0
    for k in (3,6,9):
        start = i
        for dx in range(max(0,k-6), min(6,k)+1):
            dy = k-dx
            for B in labels(6-dx,6-dy,sign):
                for j,(a,b) in enumerate(B):
                    A = B[:j] + ((a+dx,b+dy),) + B[j+1:]
                    if A[0] == A[1] and sign == -1:
                        continue
                    s = 1
                    if A[0] > A[1]:
                        A = (A[1],A[0],*A[2:])
                        s = sign
                    key = (i,idx[A])
                    c[key] = c.get(key,0) + s
                    l[key] = l.get(key,0) + s*(a+b)
                i += 1
        counts.append(i-start)
    return (sp.SparseMatrix(i,len(src),c), sp.SparseMatrix(i,len(src),l), counts)

def modpiv(M, prime):
    Z = np.array(M, dtype=np.int64) % prime
    perm = list(range(Z.shape[0]))
    J, diag = [], []
    for j in range(Z.shape[1]):
        k = len(J)
        nz = np.flatnonzero(Z[k:,j])
        if not len(nz):
            continue
        i = k + int(nz[0])
        if i != k:
            Z[[i,k]] = Z[[k,i]]
            perm[i],perm[k] = perm[k],perm[i]
        h = int(Z[k,j])
        J.append(j)
        diag.append(h)
        fac = Z[k+1:,j] * pow(h,-1,prime) % prime
        Z[k+1:,j:] = (Z[k+1:,j:] - fac[:,None]*Z[k,j:]) % prime
    return perm[:len(J)], J, diag

def pivcols(M):
    if not M.rows or not M.cols:
        return ()
    return DM.from_Matrix(M).to_sparse().rref_den()[2]

def embed(n, inds):
    return sp.SparseMatrix(n,len(inds),{(j,i):1 for i,j in enumerate(inds)})

def pivot_data(C,L,R,J):
    n = C.cols
    F = sorted(set(range(n))-set(J))
    H,d = DM.from_Matrix(C.extract(R,J)).to_sparse().inv_den(method="rref")
    H = sp.SparseMatrix(H.to_Matrix())
    d = int(d)
    common = gcd(d, *(int(v) for v in H.todok().values()))
    if d < 0:
        common = -common
    H = sp.SparseMatrix(H.rows,H.cols,{k:int(v)//common for k,v in H.todok().items()})
    d //= common
    E = embed(n,J)
    K = d*embed(n,F) - E*(H*C.extract(R,F))
    S = E*(H*L.extract(R,list(range(n))))  # S = d*T
    return K,S,d

def witness(C,L,t,prime,r):
    R,J,D = modpiv(C+t*L,prime)
    if len(J) <= r:
        return False
    h = r+1
    print("LOSS: q, prime, minor size, det =",t,prime,h,prod(D[:h])%prime)
    print("zero-based ordered rows =",R[:h])
    print("zero-based ordered columns =",J[:h],flush=True)
    return True

def test(sign):
    C,L,counts = pencil(sign)
    R,J,D = modpiv(C,p)
    R1,J1,D1 = modpiv(C+L,p)
    print("sign, shape, row counts by order =", sign,C.shape,counts)
    print("modular ranks at 0,1 =",len(J),len(J1),
          "pivot determinants =",prod(D)%p,prod(D1)%p,flush=True)
    K,S,d = pivot_data(C,L,R,J)
    if not (C*K).is_zero_matrix:
        R = list(pivcols(C.T))
        J = list(pivcols(C.extract(R,list(range(C.cols)))))
        K,S,d = pivot_data(C,L,R,J)
    assert (C*K).is_zero_matrix
    r = len(J)
    print("exact classical rank, nullity, denominator of T (bound) =",r,K.cols,d)
    if len(J1) > r:
        assert witness(C,L,1,p,r)
        return
    print("rank of L on classical kernel =",len(pivcols(L*K)),flush=True)
    defect = d*L-C*S
    V = frontier = K
    dims = [V.cols]
    while frontier.cols:
        obstruction = defect*frontier
        if not obstruction.is_zero_matrix:
            print("nonzero defect; dimensions so far =",dims,flush=True)
            for prime in (65537,65521,1000003):
                for t in range(2,r+4):
                    if witness(C,L,t,prime,r):
                        return
            raise ArithmeticError("Obstruction found but not detected by modular samples")
        W = S*frontier
        U = V.row_join(W)
        new = [j-V.cols for j in pivcols(U) if j>=V.cols]
        if not new:
            break
        frontier = W.extract(list(range(W.rows)),new)
        V = V.row_join(frontier)
        dims.append(V.cols)
    assert (defect*V).is_zero_matrix
    print("Krylov dimensions through stabilization =",dims,
          "; exact defect zero; formal nullity =",K.cols,flush=True)

for sign in (1,-1):
    test(sign)
```
