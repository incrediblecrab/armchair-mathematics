```python
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
             "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[name] = "1"

from functools import cache
from bisect import bisect_left
from math import prod, isqrt
from time import monotonic
import numpy as np
from scipy import sparse
from sympy import nextprime

@cache
def wedges(a,b,k=5,lo=(0,0)):
    if k == 1:
        return (((a,b),),) if (a,b) >= lo and (a+b)%2 == 0 else ()
    return tuple(((x,y),)+s
                 for x in range(lo[0], a//k+1)
                 for y in range(x%2,b+1,2) if (x,y) >= lo
                 for s in wedges(a-x,b-y,k-1,(x,y+1)))

@cache
def deletions(x,y):
    return tuple((i,j) for i in range(x+1) for j in range(y+1)
                 if i+j and not (i+j)%2)

def build(a,b):
    tails = [(1,0),(0,1)]
    hs = tails + [(x,y) for x in range(a+1) for y in range(b+1)
                  if x+y >= 3 and (x+y)%2]
    cols = [(h,s) for h in hs for s in wedges(a-h[0],b-h[1])]
    t = sum(len(wedges(a-x,b-y)) for x,y in tails)
    n = len(cols)
    rowid, ri, ci, v0, v1 = {}, [], [], [], []
    def add(key,c,sign,res):
        ri.append(rowid.setdefault(key,len(rowid)))
        ci.append(c)
        v0.append(sign)
        v1.append(sign*res)
    for c,(h,s) in enumerate(cols):
        for i,j in deletions(*h):
            hh = h[0]-i,h[1]-j
            add(((i,j),hh,s),c,1,sum(hh))
        for k,(x,y) in enumerate(s):
            rest = s[:k]+s[k+1:]
            for i,j in deletions(x,y):
                z = x-i,y-j
                l = bisect_left(rest,z)
                if l == len(rest) or rest[l] != z:
                    add(((i,j),h,rest[:l]+(z,)+rest[l:]),c,(-1)**(k-l),sum(z))
    def csr(v,r,c,shape):
        m = sparse.coo_matrix((np.array(v,np.int64),(r,c)),shape=shape).tocsr()
        m.eliminate_zeros()
        return m
    A,B = (csr(v,ri,ci,(len(rowid),n)) for v in (v0,v1))
    def lift(C):
        rows,js,vs = list(range(t)),list(range(t)),[1]*t
        for c in range(t,n):
            h,s = cols[c]
            beta = tails[0] if h[0] else tails[1]
            r = rowid[(h[0]-beta[0],h[1]-beta[1]),beta,s]
            sl = slice(C.indptr[r], C.indptr[r+1])
            ent = list(zip(C.indices[sl],C.data[sl]))
            assert [(j,v) for j,v in ent if j>=t] == [(c,1)]
            for j,v in ent:
                if j<t:
                    rows.append(c); js.append(j); vs.append(-v)
        return csr(vs,rows,js,(n,t))
    L0,L1 = lift(A),lift(B)
    M = [A@L0,A@L1+B@L0,B@L1]
    for U in M:
        U.eliminate_zeros()
    keep = sum(U.getnnz(axis=1) for U in M)>0
    return [U[keep].tocsr() for U in M]

def labels(M,p):
    V = M.toarray()%p
    idx = np.arange(len(V))
    R,P = [],[]
    for c in range(V.shape[1]):
        k = len(P)
        nz = np.flatnonzero(V[k:,c])
        if not len(nz): continue
        i = k+nz[0]
        V[[i,k]] = V[[k,i]]
        idx[[i,k]] = idx[[k,i]]
        R.append(int(idx[k])); P.append(c)
        u = V[k,c:]*pow(int(V[k,c]),-1,p)%p
        lo = k+1+np.flatnonzero(V[k+1:,c])
        V[lo,c:] = (V[lo,c:]-V[lo,c,None]*u)%p
    return R,P

def invmod(W,p):
    n = len(W)
    V = np.hstack((W%p,np.eye(n,dtype=np.int64)))
    for c in range(n):
        nz = np.flatnonzero(V[c:,c])
        if not len(nz): return None
        i = c+nz[0]
        V[[i,c]] = V[[c,i]]
        V[c,c:] = V[c,c:]*pow(int(V[c,c]),-1,p)%p
        lo = np.flatnonzero(V[:,c])
        lo = lo[lo != c]
        V[lo,c:] = (V[lo,c:]-V[lo,c,None]*V[c,c:])%p
    return V[:,n:].astype(np.float64)

def bm(seq,p):
    C,B,L,m,b = [1],[1],0,1,1
    for i in range(len(seq)):
        d = sum(x*seq[i-j] for j,x in enumerate(C) if j<=i)%p
        if d == 0:
            m += 1
            continue
        T = C[:]
        f = d*pow(b,-1,p)%p
        C += [0]*max(0,m+len(B)-len(C))
        for j,x in enumerate(B): C[m+j] = (C[m+j]-f*x)%p
        if 2*L<=i: L,B,m,b = i+1-L,T,1,d
        else: m += 1
    while len(C)>1 and not C[-1]: C.pop()
    return C

def certify_mod(M,U,R,P,F,p):
    W = U[0][:,P]
    V = invmod(W,p)
    if V is None: return None
    t,k = M[0].shape[1],len(F)
    # All floating-point products are integer-exact, including the sum
    # of the two matrix products below. Residuals use integer arithmetic.
    assert 2*max(t,k)*(p-1)**2 < 2**52
    def red(x):
        return x-p*np.floor(x/p)
    T1,T2 = (red(-V @ (u%p).astype(np.float64)) for u in U[1:])
    Z = np.zeros((t,k),np.float64)
    Z[P,:] = red(-V @ (U[0][:,F]%p).astype(np.float64))
    Z[F,:] = np.eye(k)
    coef = [Z]
    rng = np.random.default_rng(21657)
    u,v = rng.integers(p,size=t).astype(float),rng.integers(p,size=k).astype(float)
    def sample(X): return int(red(red(u @ X) @ v))
    seq = [sample(Z)]
    target = 8
    while target <= 8*len(P)+64:
        while len(coef)<target:
            X = np.zeros_like(Z)
            val = T1 @ coef[-1]
            if len(coef)>1: val += T2 @ coef[-2]
            X[P,:] = red(val)
            coef.append(X); seq.append(sample(X))
        D = bm(seq,p)
        if len(D)+2 < target:
            I = [X.astype(np.int64) for X in coef]
            assert len(D)*(p-1)**2 < 2**63
            def conv(i):
                return sum(D[j]*I[i-j] for j in range(min(i+1,len(D))))%p
            if not conv(target-1).any() and not conv(target-2).any():
                N = [conv(j) for j in range(target-2)]
                while not N[-1].any(): N.pop()
                assert np.array_equal(N[0][F,:],np.eye(k,dtype=np.int64))
                for i in range(len(N)+2):
                    res = sum(M[h] @ N[i-h] for h in range(3) if 0<=i-h<len(N))
                    if (res%p).any():
                        raise ArithmeticError(("full polynomial kernel failed",p,i))
                return len(D)-1,len(N)-1
        target *= 2
    raise ArithmeticError(("no reconstructed kernel",p))

for a in (8,9,10):
    start = monotonic()
    M = build(a,a-1)
    R,P = labels(M[0],1009)
    F = sorted(set(range(M[0].shape[1]))-set(P))
    U = [m[R,:].toarray() for m in M]
    r = len(P)
    # On |q|=1, every entry is bounded by the sum of absolute
    # coefficients. Hadamard and Cauchy then bound every coefficient
    # of *every* (r+1)-minor by the number H below.
    S = sum(abs(m) for m in M)
    S = S.multiply(S)
    def had(axis):
        sq = sorted(map(int,np.asarray(S.sum(axis=axis)).ravel()),reverse=True)
        return isqrt(prod(sq[:r+1]))
    H = min(had(0),had(1))
    print("degree",(a,a-1),"shape",M[0].shape,"r",r,"coefficient bound bits",
          H.bit_length(),flush=True)
    accumulated,count,p = 1,0,1009
    skipped,profiles = [],{}
    while accumulated<=H:
        result = certify_mod(M,U,R,P,F,p)
        if result is None:
            skipped.append(p)
        else:
            accumulated *= p
            count += 1
            profiles[result] = profiles.get(result,0)+1
            if count == 1 or count%20 == 0:
                print(" verified primes",count,"product bits",accumulated.bit_length(),
                      "degrees (den,num)",result,"seconds",round(monotonic()-start,1),
                      flush=True)
        last = p
        p = int(nextprime(2000000 if p==1009 else p))
    print("CERTIFIED over Q(q): bidegree",(a,a-1),"rank",r,"nullity",len(F),
          "prime count",count,"last",last,"skipped",skipped,"product bits",
          accumulated.bit_length(),"kernel degree profiles",profiles,
          "seconds",round(monotonic()-start,1),flush=True)
```
