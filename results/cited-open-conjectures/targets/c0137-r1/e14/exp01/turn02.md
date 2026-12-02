```python
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from sympy import cyclotomic_poly

def base(p, q):
    n = (p-1)*(q-1)
    a = [1, -1] + [0]*(n-1)
    for k in (p, q):
        for j in range(k, n+1):
            a[j] += a[j-k]
    return np.array(a[::2], dtype=np.int64)

def trim(a):
    ix = np.flatnonzero(a)
    return a[:ix[-1]+1] if ix.size else a[:0]

def divrem(a, b, l):
    assert len(b)
    if len(a) < len(b):
        return a[:0], a.copy()
    r = a.copy()
    q = np.zeros(len(a)-len(b)+1, dtype=np.int64)
    inv = pow(int(b[-1]), -1, l)
    for j in reversed(range(len(q))):
        c = int(r[j+len(b)-1])*inv % l
        if c:
            q[j] = c
            r[j:j+len(b)] -= c*b
    return q, trim(r[:len(b)-1] % l)

def gcd(a, b, l):
    while len(b):
        a, b = b, divrem(a, b, l)[1]
    return a * pow(int(a[-1]), -1, l) % l

def resultant(a, b, l):
    v = 1
    while len(b) > 1:
        m, n = len(a)-1, len(b)-1
        r = divrem(a, b, l)[1]
        if not len(r):
            return 0
        if m*n % 2:
            v = -v
        v = v * pow(int(b[-1]), m-len(r)+1, l) % l
        a, b = b, r
    return v * pow(int(b[0]), len(a)-1, l) % l if len(b) else 0

def berlekamp(h, l):
    n = len(h)-1
    # Float64 stores these integer field operations exactly: even before
    # reduction, every dot product has absolute value below 2^53.
    assert n*l**3 < 2**53 and 0 < l < n
    tail = -h[:-1] % l
    tab = np.empty((l,n))
    tab[0] = tail
    for j in range(1,l):
        v = tab[j-1]
        w = v[-1]*tail
        w[1:] += v[:-1]
        tab[j] = w % l
    M = np.empty((n,n))
    v = np.zeros(n)
    v[0] = 1
    for j in range(n):
        M[:,j] = v
        w = np.einsum("i,ij->j", v[-l:], tab)
        w[l:] += v[:-l]
        v = w % l
    M.flat[::n+1] -= 1
    A = M.copy()
    piv = []
    for lo in range(0,n,32):
        hi = min(n, lo+32)
        r = len(piv)
        S = A[r:,lo:hi].copy()
        L = np.zeros_like(S)
        perm = np.arange(len(S))
        k = 0
        for j in range(hi-lo):
            candidates = np.flatnonzero(S[k:,j] % l)
            if not len(candidates):
                continue
            t = k+int(candidates[0])
            if t != k:
                S[[k,t]] = S[[t,k]]
                L[[k,t]] = L[[t,k]]
                perm[[k,t]] = perm[[t,k]]
            z = (S[k+1:,j]*pow(int(S[k,j]), -1, l)) % l
            L[k+1:,k] = z
            S[k+1:,j:] = (S[k+1:,j:] - z[:,None]*S[k,j:]) % l
            piv.append(lo+j)
            k += 1
        A[r:,lo:hi] = S
        if k and hi < n:
            T = A[r:,hi:][perm]
            for i in range(1,k):
                T[i] = (T[i] - L[i,:i] @ T[:i]) % l
            T[k:] = (T[k:] - L[k:,:k] @ T[:k]) % l
            A[r:,hi:] = T
    free = sorted(set(range(n)).difference(piv))
    V = np.zeros((n,len(free)))
    V[free,:] = np.eye(len(free))
    for i in reversed(range(len(piv))):
        j = piv[i]
        V[j] = (-(A[i,j+1:] @ V[j+1:])*pow(int(A[i,j]), -1, l)) % l
    assert np.all((M @ V) % l == 0)
    return V.astype(np.int64).T

def factors(h, l):
    deriv = trim(np.arange(1,len(h))*h[1:] % l)
    if len(gcd(h,deriv,l)) != 1:
        return None
    basis = berlekamp(h,l)
    fs = [h]
    for v in basis:
        out = []
        for f in fs:
            r = divrem(trim(v),f,l)[1]
            for a in range(l):
                if len(r) <= 1:
                    break
                w = r.copy()
                w[0] = (w[0]-a) % l
                g = gcd(f,w,l)
                if len(g) == 1:
                    continue
                out.append(g)
                f, rem = divrem(f,g,l)
                assert not len(rem)
                r = divrem(r,f,l)[1]
            if len(f) > 1:
                out.append(f)
        fs = out
        if len(fs) == len(basis):
            break
    assert len(fs) == len(basis)
    z = np.array([1], dtype=np.int64)
    for f in fs:
        z = np.convolve(z,f) % l
    assert np.array_equal(z,h)
    return sorted(fs,key=lambda f:(len(f),tuple(f)))

def sieve(h, ds, l, possible):
    fs = factors(h % l,l)
    if fs is None:
        print("prime",l,"not squarefree",flush=True)
        return possible
    degs = [len(f)-1 for f in fs]
    print("prime",l,"Berlekamp nullity",len(fs),"degrees",degs,flush=True)
    if len(fs) > 22:
        return possible
    size = 1 << len(fs)
    deg = np.zeros(size,dtype=np.int32)
    for i,k in enumerate(degs):
        b = 1 << i
        deg[b:2*b] = deg[:b]+k
    alive = np.isin(deg,list(possible))
    print("entering subsets",int(alive.sum()),flush=True)
    for d in ds:
        C = np.array(cyclotomic_poly(d,polys=True).all_coeffs()[::-1],
                     dtype=np.int64) % l
        row = [resultant(C,f,l) for f in fs]
        prod = np.ones(size,dtype=np.int32)
        for i,k in enumerate(row):
            b = 1 << i
            prod[b:2*b] = prod[:b]*k % l
        assert prod[-1] == 1
        alive &= prod == 1
        print("d",d,"row",row,"survivors",int(alive.sum()),flush=True)
        if not alive.any():
            break
    if 0 < alive.sum() <= 20:
        print("surviving masks",np.flatnonzero(alive).tolist(),flush=True)
    return set(map(int,deg[alive]))

for p,q,ds in [(13,307,[3,9,17,51,153]), (7,571,[3,5,15,19,57,95,285])]:
    h = base(p,q)  # Turn 1 certified no cyclotomics in either base.
    D = len(h)-1
    possible = set(range(1,D))
    if p == 7:
        s = {0}
        for k in (18,20,20,46,55,55,646,850):
            s |= {i+k for i in s}
        possible &= s
    print("u",p*q,"degree",D,flush=True)
    for l in (31,43,47):
        possible = sieve(h,ds,l,possible)
        if not possible:
            print("CERTIFIED irreducible: no subset remains to lift",flush=True)
            break
    else:
        print("remaining proper degrees",sorted(possible),flush=True)
```
