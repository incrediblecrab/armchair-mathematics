```python
from pathlib import Path
import json
from math import prod
import numpy as np
from scipy import sparse
from sympy import ZZ, nextprime
from sympy.polys.matrices import DomainMatrix

work = Path("/tmp/g26_tails_uv1x1yry")

def pivot_labels(M, p):
    V = M.toarray() % p
    idx = np.arange(V.shape[0])
    R, P = [], []
    for c in range(V.shape[1]):
        k = len(P)
        nz = np.flatnonzero(V[k:, c])
        if not len(nz):
            continue
        i = k + nz[0]
        V[[i,k]] = V[[k,i]]
        idx[[i,k]] = idx[[k,i]]
        R.append(int(idx[k]))
        P.append(c)
        u = V[k, c:] * pow(int(V[k,c]), -1, p) % p
        lo = k+1 + np.flatnonzero(V[k+1:, c])
        V[lo, c:] = (V[lo, c:] - V[lo, c, None]*u) % p
    return R, P

def invmod(W, p):
    n = len(W)
    V = np.hstack((W % p, np.eye(n, dtype=np.int64)))
    for c in range(n):
        nz = np.flatnonzero(V[c:,c])
        if not len(nz):
            return None
        i = c+nz[0]
        V[[i,c]] = V[[c,i]]
        V[c,c:] = V[c,c:]*pow(int(V[c,c]), -1, p) % p
        lo = np.flatnonzero(V[:,c])
        lo = lo[lo != c]
        V[lo,c:] = (V[lo,c:] - V[lo,c,None]*V[c,c:]) % p
    return V[:, n:]

def berlekamp(s,p):
    C, B, l, shift, b = [1], [1], 0, 1, 1
    for n in range(len(s)):
        disc = sum(x*s[n-i] for i,x in enumerate(C) if i<=n) % p
        if not disc:
            shift += 1
            continue
        old = C[:]
        factor = disc * pow(b,-1,p) % p
        C.extend([0]*max(0,len(B)+shift-len(C)))
        for i,x in enumerate(B):
            C[i+shift] = (C[i+shift]-factor*x) % p
        if 2*l <= n:
            l, B, b, shift = n+1-l, old, disc, 1
        else:
            shift += 1
    while len(C)>1 and not C[-1]:
        C.pop()
    return C

def scalar_den(M,R,P,F,p):
    t, k = M[0].shape[1], len(F)
    rows = [U[R,:].toarray() for U in M]
    inv = invmod(rows[0][:,P],p)
    if inv is None:
        return None
    T1,T2 = [(-inv @ U) % p for U in rows[1:]]
    Z = np.zeros((t,k),np.int64)
    Z[P,:] = (-inv @ rows[0][:,F]) % p
    Z[F,:] = np.eye(k,dtype=np.int64)
    rng = np.random.default_rng(21657)
    u,v = rng.integers(p,size=t),rng.integers(p,size=k)
    def sample(X):
        return int((u @ X % p) @ v % p)
    coeff, seq = [Z], [sample(Z)]
    target = 8
    while True:
        while len(coeff) < target:
            X = np.zeros_like(Z)
            U = T1 @ coeff[-1]
            if len(coeff)>1:
                U += T2 @ coeff[-2]
            X[P,:] = U % p
            coeff.append(X)
            seq.append(sample(X))
        D = berlekamp(seq,p)
        def conv(i):
            Y = np.zeros_like(Z)
            for j in range(min(i+1,len(D))):
                Y += D[j]*coeff[i-j]
            return Y % p
        if len(D)+2 < target and not conv(target-1).any() and not conv(target-2).any():
            N = [conv(j) for j in range(target-2)]
            while not N[-1].any():
                N.pop()
            for j in range(len(N)+2):
                res = sum(M[h] @ N[j-h] for h in range(3) if 0<=j-h<len(N))
                if (res % p).any():
                    print("nonzero formal modular obstruction", j, p, flush=True)
                    return None
            return D, len(N)-1
        assert target < 8*len(P)+32
        target *= 2

def domain(W):
    a = W.tocoo()
    d = {}
    for i,j,x in zip(a.row,a.col,a.data):
        if x:
            d.setdefault(int(i),{})[int(j)] = ZZ(int(x))
    return DomainMatrix(d, W.shape, ZZ)

for a in (8,9,10):
    M = [sparse.load_npz(work / f"{a}_M{j}.npz") for j in range(3)]
    R,P = pivot_labels(M[0],1009)
    F = sorted(set(range(M[0].shape[1]))-set(P))
    (work / f"{a}_labels.json").write_text(json.dumps([R,P,F]))
    vals = []
    primes = [1009]+[int(nextprime(1000000+1000*j)) for j in range(5)]
    for p in primes:
        result = scalar_den(M,R,P,F,p)
        if result is not None:
            D,h = result
            vals.append([p,D,h])
            print("degree", (a,a-1), "prime",p, "verified polynomial kernel columns",len(F),
                  "common denominator degree",len(D)-1,"numerator degree",h,flush=True)
        (work / f"{a}_denmod.json").write_text(json.dumps(vals))
    W = domain(M[0][R,:][:,P])
    num, den = W.inv_den(method="rref")
    num, den = num.cancel_denom(den)
    data = [(int(i),int(j),int(x)) for (i,j),x in num.to_dok().items() if x]
    (work / f"{a}_inv.json").write_text(json.dumps([int(den),data]))
    print("classical inverse: denominator",int(den),"nnz",len(data),
          "max numerator bits",max(abs(x).bit_length() for i,j,x in data),flush=True)
```
