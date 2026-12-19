```python
from functools import cache
from math import gcd
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix

@cache
def parts(n, bound):
    if n == 0:
        return ((),)
    return tuple((i,) + t for i in range(min(n, bound), 0, -1)
                 for t in parts(n-i, i))

@cache
def four(s):
    return tuple(tuple(i+x for i, x in enumerate(reversed(t+(0,)*(4-len(t)))))
                 for t in parts(s, s) if len(t) <= 4)

@cache
def states(s):
    return sorted((a,b) for i in range(s+1) for a in four(i) for b in four(s-i))

@cache
def moves(ab, k):
    out = []
    for side, t in enumerate(ab):
        for i, a in enumerate(t):
            h = a+k
            if h in t:
                continue
            u = tuple(sorted(t[:i]+t[i+1:]+(h,)))
            sign = (-1)**sum(a < z < h for z in t)
            out.append(((u,ab[1]) if side == 0 else (ab[0],u), a, sign))
    return out

def pivots(M, p=1009):
    E = np.array(M, dtype=np.int64) % p
    ids, cols, det = list(range(len(E))), [], 1
    for j in range(E.shape[1]):
        r = len(cols)
        nz = np.flatnonzero(E[r:,j])
        if not len(nz):
            continue
        i = r+int(nz[0])
        E[[r,i]] = E[[i,r]]
        ids[r],ids[i] = ids[i],ids[r]
        v = int(E[r,j])
        det = det*v % p
        factors = E[r+1:,j]*pow(v,-1,p) % p
        E[r+1:,j:] = (E[r+1:,j:] - factors[:,None]*E[r,j:]) % p
        cols.append(j)
    return ids[:len(cols)], cols, det  # minor in pivot order, not sorted row order

def matrices(eps):
    def canonical(ab):
        return ab[0] < ab[1] or (eps == 1 and ab[0] == ab[1])
    targets = [ab for ab in states(9) if canonical(ab)]
    idx = {ab:j for j,ab in enumerate(targets)}
    sources = [(k,ab) for k in range(1,10) for ab in states(9-k) if canonical(ab)]
    A = np.zeros((len(sources),len(targets)), dtype=np.int64)
    B = np.zeros_like(A)
    for i,(k,ab) in enumerate(sources):
        for u,a,sign in moves(ab,k):
            if u[0] > u[1]:
                u,sign = u[::-1],sign*eps
            if u in idx:
                j = idx[u]
                A[i,j] += sign
                B[i,j] += sign*a
    return A,B,sources,targets

def primitive_inverse(W):
    dm = DomainMatrix.from_Matrix(sp.Matrix(W.tolist())).convert_to(sp.ZZ)
    n,h = dm.inv_den()
    h = int(h)
    n = np.array([[int(v) for v in row] for row in n.to_Matrix().tolist()], dtype=object)
    g = abs(h)
    for v in n.flat:
        g = gcd(g,v)
    if h < 0:
        g = -g
    return n//g,h//g

def check(eps):
    A,B,src,tgt = matrices(eps)
    R,P,det = pivots(A)
    r = len(P)
    F = sorted(set(range(len(tgt)))-set(P))
    print("uncapped swap, shape, ranks mod 1009 at 0,1,2, pivot-order minor at 0:",
          eps,A.shape,[r]+[len(pivots(A+c*B)[1]) for c in (1,2)],det,flush=True)
    N,h = primitive_inverse(A[np.ix_(R,P)])
    A,B = A.astype(object),B.astype(object)
    AP,BP = A[:,P],B[:,P]
    assert np.array_equal(AP[R,:] @ N,h*np.eye(r,dtype=object))
    H = np.zeros((len(tgt),len(F)),dtype=object)
    H[F,:] = h*np.eye(len(F),dtype=object)
    H[P,:] = -N @ A[np.ix_(R,F)]
    BH = B @ H
    U = -N @ BH[R,:]
    T = -N @ BP[R,:]
    L = AP @ T + h*BP
    print("inverse denominator, free dual coordinates:",h,[tgt[i] for i in F],flush=True)

    def verify(Y,label):
        nz = np.argwhere(Y != 0)
        if len(nz):
            i,j = map(int,nz[0])
            print("FAIL",label,"nonzeros",len(nz),"first row",src[i],
                  "free index",j,"residual",Y[i,j],flush=True)
            return False
        return True

    if not verify(A @ H,"order zero") or not verify(h*BH + AP @ U,"order one"):
        return 0
    V = U
    for j in range(r):
        if not verify(L @ V,("Krylov",j)):
            return 0
        if j+1 < r:
            V = T @ V
    print("all integer residuals zero through Krylov power",r-1,
          "; independent rational lifts",len(F),flush=True)
    return len(F)

print("Total certified formal harmonics:",sum(check(eps) for eps in (1,-1)),flush=True)
```
