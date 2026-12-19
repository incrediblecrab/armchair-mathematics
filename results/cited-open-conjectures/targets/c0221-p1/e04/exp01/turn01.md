```python
from itertools import combinations, permutations, product
from functools import lru_cache
from math import comb
from random import Random
import numpy as np
import sympy as sp

p = 1009

@lru_cache(None)
def comps(n, d):
    if n == 1:
        return [(d,)]
    return [(i,) + a for i in range(d + 1) for a in comps(n - 1, d - i)]

def kernel_mod(A):
    A = np.asarray(A, dtype=np.int64).copy() % p
    h, w = A.shape
    piv = []
    for c in range(w):
        i = len(piv)
        nz = np.flatnonzero(A[i:, c])
        if not len(nz):
            continue
        j = i + int(nz[0])
        if i != j:
            A[[i, j]] = A[[j, i]]
        A[i, c:] = A[i, c:] * pow(int(A[i, c]), -1, p) % p
        below = i + nz[1:]
        if len(below):
            A[below, c:] = (A[below, c:] - A[below, c, None] * A[i, c:]) % p
        piv.append(c)
        if len(piv) == h:
            break
    free = sorted(set(range(w)) - set(piv))
    K = np.zeros((w, len(free)), dtype=np.int64)
    K[free, np.arange(len(free))] = 1
    for i in reversed(range(len(piv))):
        c = piv[i]
        K[c] = -(A[i, c+1:] @ K[c+1:]) % p
    return K

def tables(n, B):
    b = comps(n, B)
    pos = {x:i for i,x in enumerate(b)}
    out = [(k,a) for k in range(1,B+1) for a in comps(n,B-k)]
    src = np.array([[pos[a[:j]+(a[j]+k,)+a[j+1:]] for j in range(n)]
                    for k,a in out], dtype=np.int64)
    return b, pos, out, src

def pure_apply(H, src, w):
    return sum(w[:,j,None] * H[src[:,j]] for j in range(src.shape[1]))

def classical_pure(n, B, b, pos):
    N = comb(n,2)
    C = [c for c in product(*(range(i+1) for i in range(n))) if sum(c)==N-B]
    H = np.zeros((len(b),len(C)), dtype=np.int64)
    for v in permutations(range(n)):
        sg = (-1)**sum(v[i]>v[j] for i,j in combinations(range(n),2))
        for u,c in enumerate(C):
            a = tuple(x-y for x,y in zip(v,c))
            if min(a)>=0:
                H[pos[a],u] = sg
    return H

def weighted_pure(b, pos, out, src, w):
    # Pure rows with a_last=0 solve every b_last>0 directly from b_last=0.
    boundary = {a:i for i,a in enumerate(x for x in b if not x[-1])}
    E = np.zeros((len(b),len(boundary)), dtype=np.int64)
    for a,i in boundary.items():
        E[pos[a],i] = 1
    for i,(k,a) in enumerate(out):
        if not a[-1]:
            E[src[i,-1]] = (-pow(int(w[i,-1]),-1,p) *
                            (w[i,:-1] @ E[src[i,:-1]])) % p
    K = kernel_mod(pure_apply(E,src,w))
    H = (E @ K) % p
    assert not np.any(pure_apply(H,src,w) % p)
    return H

def mixed(n,s,H,src,w):
    Is = list(combinations(range(n),s))
    Js = list(combinations(range(n),s-1))
    d = H.shape[1]
    M = np.zeros((len(Js),len(src),len(Is),d), dtype=np.int64)
    for u,J in enumerate(Js):
        for j in range(n):
            if j not in J:
                v = Is.index(tuple(sorted((*J,j))))
                sign = (-1)**sum(i<j for i in J)
                M[u,:,v,:] = sign*w[:,j,None]*H[src[:,j]]
    return M.reshape(len(Js)*len(src),len(Is)*d)

def exact_mixed_rank(M):
    K = kernel_mod(M)
    r = M.shape[1]-K.shape[1]
    # Lift each modular kernel column to a rational relation and verify over Z.
    for v in K.T:
        for den in range(1,65):
            z = (v*den+p//2)%p-p//2
            if not np.any(M @ z):
                break
        else:
            from sympy.polys.matrices import DomainMatrix
            A = np.unique(M[np.any(M != 0,axis=1)],axis=0)
            return DomainMatrix.from_Matrix(sp.Matrix(A.tolist())).rank()
    return r

rng = Random(260103)
for n in (4,5):
    t = np.array(rng.sample(range(2,p-12),n),dtype=np.int64)
    print("n,p,t =", n,p,t.tolist(),flush=True)
    for B in range(1,comb(n,2)+1):
        b,pos,out,src = tables(n,B)
        w0 = np.ones_like(src)
        w = (t + np.array([a for k,a in out])) % p
        H0 = classical_pure(n,B,b,pos)
        assert not np.any(pure_apply(H0,src,w0))
        assert kernel_mod(H0).shape[1] == 0
        # The Artin-basis derivatives above have the full coinvariant dimension.
        H1 = weighted_pure(b,pos,out,src,w)
        result = []
        for s in (2,3):
            M0 = mixed(n,s,H0,src,w0)
            R = comb(n,s)*(len(b)-H0.shape[1]) + exact_mixed_rank(M0)
            M1 = mixed(n,s,H1,src,w)
            Ncol = len(b)*comb(n,s)
            R1 = Ncol - kernel_mod(M1).shape[1]
            result.append((s,Ncol,R,R1))
        print("B",B,"pure nullities",H0.shape[1],H1.shape[1],
              "(s,columns,rank_Q_at_zero,rank_Fp_weighted)",result,flush=True)
```
