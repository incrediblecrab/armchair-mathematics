```python
from itertools import permutations
from collections import Counter
import numpy as np
import sympy as sp

E = tuple(range(5))
S = list(permutations(E))
A = [p for p in S if sum(p[i] > p[j] for i in E for j in range(i+1,5)) % 2 == 0]
def conj(x,g):
    return tuple(g[x[g.index(i)]] for i in E)

K = sorted({conj((0,2,1,4,3),g) for g in A})
n = len(K)
T = np.array([[K.index(conj(x,y)) for y in K] for x in K])
pre = np.argsort(T,axis=0)
ix = np.arange(n)
acts = [tuple(K.index(conj(x,g)) for x in K) for g in S]
def sq(U):
    return np.einsum('bzy,by->bz',U[:,pre],U)
def jac(p):
    J = np.vstack((-np.eye(n,dtype=np.int64),np.ones(n,dtype=np.int64)))
    for j in range(n):
        np.add.at(J[:,j],T[:,j],p)
        np.add.at(J[:,j],T[j,:],p)
    return J
def lifts(mask,kmax):
    v = (mask >> ix) & 1
    piv,ker = {},[0]
    for j,c in enumerate(map(int,(1<<np.arange(n+1)) @ (jac(v)%2))):
        h = 1<<j
        while c and (i:=c.bit_length()-1) in piv:
            t,b = piv[i]
            c,h = c^t,h^b
        if c:
            piv[c.bit_length()-1] = (c,h)
        else:
            ker += [t^h for t in ker]
    U = v[None,:]
    for k in range(1,kmax):
        M = 1<<k
        diff = U-sq(U)
        assert np.all(diff%M == 0) and np.all(U.sum(axis=1)%M == 0)
        rhs = (((diff//M)&1) @ (1<<ix)) | (((-U.sum(axis=1)//M)&1)<<n)
        h = np.zeros_like(rhs)
        for i in sorted(piv,reverse=True):
            on = (rhs>>i)&1
            rhs ^= on*piv[i][0]
            h ^= on*piv[i][1]
        ok = rhs == 0
        H = (h[ok,None]^np.array(ker)).ravel()
        U = np.repeat(U[ok],len(ker),axis=0)+M*((H[:,None]>>ix)&1)
    return U
def detects(B,M):
    B = B%M
    while B.shape[1]:
        nz = np.argwhere(B%2)
        if not len(nz):
            if M == 2:
                return False
            B,M = B//2,M//2
            continue
        i,j = nz[0]
        B[[0,i]] = B[[i,0]]
        B[:,[0,j]] = B[:,[j,0]]
        unit = pow(int(B[0,0]),-1,M)
        B = (B[1:,1:] - unit*B[1:,0,None]*B[0,None,1:])%M
    return True

# If g fixes p modulo M, two exact solutions u and g.u in this ball have
# difference in the saturated lattice of vectors of sum zero on every g-cycle.
# Test whether J(p) on that lattice has no primitive kernel vector modulo M.
def difference_basis(act):
    seen = set()
    cols = []
    for i in range(n):
        if i not in seen:
            seen.add(i)
            j = act[i]
            while j != i:
                seen.add(j)
                b = np.zeros(n,dtype=np.int64)
                b[i],b[j] = -1,1
                cols.append(b)
                j = act[j]
    return np.array(cols).T if cols else np.empty((n,0),dtype=np.int64)
bases = [difference_basis(a) for a in acts]
print("K",K,flush=True)
for mask in [0x7f7,0x1573,0x28c,0x9]:
    U = lifts(mask,11)
    stab = [i for i,a in enumerate(acts) if all((mask>>j^mask>>a[j])&1 == 0 for j in range(n))]
    print("mask",hex(mask),"binary stabilizer",[(i,S[i]) for i in stab],flush=True)
    for M in [8,16,32]:
        bins = np.unique(U%M,axis=0)
        freq = Counter()
        for p in bins:
            J = jac(p)
            H = tuple(i for i in stab if np.array_equal(p,p[list(acts[i])])
                      and detects(J@bases[i],M))
            freq[H] += 1
        print(" M",M,"balls per certified symmetry tuple",dict(freq),flush=True)
    M = 256
    X = np.unique(U%M,axis=0)
    print("distinct projected mod 256",len(X),"sample",X[0].tolist())
    print("constant coordinates",[(i,int(X[0,i])) for i in range(n) if np.all(X[:,i]==X[0,i])])
    print("constant pair sums/differences",
          [(i,j,s,int((X[0,i]+s*X[0,j])%M))
           for i in range(n) for j in range(i) for s in [1,-1]
           if np.all((X[:,i]+s*X[:,j]-X[0,i]-s*X[0,j])%M==0)],flush=True)
    # Reconstruct the simplest affine linear congruences satisfied by all
    # projected points using a row lattice dual, then LLL in dimension 16.
    from sympy.matrices.normalforms import hermite_normal_form
    X = np.column_stack((X,np.ones(len(X),dtype=np.int64)))
    H = hermite_normal_form(sp.Matrix(np.vstack((X,M*np.eye(n+1,dtype=np.int64))).T))
    D = M*H.inv()
    assert all(x.q==1 for x in D)
    L = sp.Matrix(D.rows,D.cols,[int(x) for x in D]).lll()
    print("short affine relations (last coordinate constant)",
          [list(L.row(i)) for i in range(n+1) if L.row(i).norm()**2 < 100],flush=True)
```
