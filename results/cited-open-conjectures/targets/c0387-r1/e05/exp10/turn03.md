```python
from math import comb, prod, sqrt
from itertools import permutations
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "1"
import numpy as np
from sympy import prevprime

# Extend the pair-word scan exhaustively. Meet in the middle at a matching;
# propagate the terminal marginal by the transpose of the initial transfer.
NMAX = 12
P = []
p = 2**20
while len(P) < 16:
    p = int(prevprime(p))
    P.append(p)

def marginals(z):
    Q = [(a,b,z-a-b) for a in range(z//3+1) for b in range(a,(z-a)//2+1)]
    idx = {q:i for i,q in enumerate(Q)}
    N = len(Q)
    K = np.zeros((N,N), np.int64)
    X = np.zeros((N,z+1), np.int64)
    C, M = X.copy(), X.copy()
    for i,(a,b,c) in enumerate(Q):
        for u in range(a+1):
            for v in range(b+1):
                for w in range(c+1):
                    X[i,u+v+w] += 1
                    K[i,idx[tuple(sorted((u+b-v,v+c-w,w+a-u)))]] += 1
        orders = set(permutations((a,b,c)))
        C[i] = len(orders)*X[i]
        for x,y,t in orders:
            M[i,x:x+t+1] += (x+1)*(y+1)
    D = K.sum(axis=1)
    assert D.tolist() == [prod(u+1 for u in q) for q in Q]
    return K,D,X[:,None,:],np.stack((C,M),axis=1)

def levels(F,T,D,depth,p):
    N,_,h = F.shape
    out = []
    for j in range(depth+1):
        m = F.shape[1]
        out.append(np.ascontiguousarray(F.transpose(1,0,2).reshape(m,-1)))
        if j != depth:
            U = T @ F.reshape(N,-1)
            V = D[:,None,None]*F
            F = np.concatenate(((V.astype(np.int64)%p).astype(float),
                                (U.astype(np.int64)%p).astype(float).reshape(N,m,h)),axis=1)
    return out

# Each individual dot product below is an exact integer operation: the
# nonnegative sum and every intermediate partial sum fit in 53 bits.
L = {n:[] for n in range(1,NMAX+1)}
for k in range((3*NMAX+2)//2+2):
    z = 2*k
    K,D,X,E = marginals(z)
    active = [n for n in L if k <= (3*n+2)//2+1]
    N = len(D)
    leftdepth = max(n//2 for n in active)
    rightdepth = max((n-1)//2 for n in active)
    hubmax = max(comb(j+2,2)*comb(z-j+2,2) for j in range(z+1))
    # Start anywhere; drop the closure condition to bound the number of walks.
    bound = comb(z+5,5)*hubmax*int(max(D))**NMAX
    vals = {n:np.zeros(2**n,dtype=object) for n in active}
    modulus = 1
    for p in P:
        assert N*(z+1)*(p-1)**2 < 2**53
        assert int(max(max(D),max(K.sum(axis=0))))*(p-1) < 2**53
        left = levels((X%p).astype(float),K.astype(float),D.astype(float),leftdepth,p)
        right = levels((E%p).astype(float),K.T.astype(float),D.astype(float),rightdepth,p)
        inv = pow(modulus,-1,p)
        for n in active:
            a,b = n//2,(n-1)//2
            r = (left[a] @ right[b].T).astype(np.int64).ravel()%p
            old = vals[n]
            digit = ((r - (old%p).astype(np.int64))*inv)%p
            vals[n] = old + modulus*digit.astype(object)
        modulus *= p
        if modulus > bound:
            break
    assert modulus > bound
    for n in active:
        assert max(vals[n]) <= comb(z+5,5)*hubmax*int(max(D))**n
        L[n].append(vals[n])

assert [v[2] for v in L[2]] == [1,96,2415,28197,204006,1067235]

def label(n,i):
    a,b = n//2,(n-1)//2
    l,r = divmod(i,2**(b+1))
    return (''.join("=!"[(l>>j)&1] for j in range(a)) +
            ''.join("=!"[(r>>(j+1))&1] for j in reversed(range(b))) +
            ":"+"CM"[r%2])

def simple_negative_certificate(g):
    # Approximation selects separators only. The certificate consists of exact
    # alternating signs at rational arguments between 0 and -infinity.
    roots = np.roots(np.array(g[::-1],dtype=float))
    if any(v.real>=0 or v.imag!=0 for v in roots):
        return False
    r = sorted(-v.real for v in roots)
    last = 0
    for j,(u,v) in enumerate(zip(r,r[1:]),1):
        sep = sqrt(u*v)
        if sep <= last:
            return False
        last = sep
        a,b = sep.as_integer_ratio()
        num,den = g[-1],1
        for c in reversed(g[:-1]):
            den *= b
            num = -a*num+c*den
        if num*(-1)**j <= 0:
            return False
    return True

for n,counts in L.items():
    d,s = 4+3*n,2+3*n
    h = [sum((-1)**j*comb(d+1,j)*counts[i-j] for j in range(i+1))
         for i in range(len(counts))]
    assert np.array_equal(h[-1],h[s-len(h)+1])
    g = []
    for i in range(s//2+1):
        g.append(h[i]-sum(comb(s-2*a,i-a)*v for a,v in enumerate(g)))
    gs = list(zip(*(x.tolist() for x in g)))
    distinct = set(gs)
    neg = [i for i,v in enumerate(gs) if min(v)<0]
    noncert = [v for v in distinct if not simple_negative_certificate(v)]
    top = min(range(len(gs)),key=lambda i:gs[i][-1])
    print("n, profiles, distinct, negative profiles, zero entries, distinct without simple-negative-root certificate:",
          n,len(gs),len(distinct),len(neg),sum(v==0 for q in gs for v in q[1:]),len(noncert))
    print("least last:",label(n,top),gs[top][-1],
          "also minimizes every coordinate:", all(min(row)==v for row,v in zip(g,gs[top])),flush=True)
    for i in neg[:3]:
        print("NEGATIVE",n,label(n,i),[int(v[i]) for v in counts],gs[i])
    if noncert:
        q = noncert[0]
        print("root follow-up:",n,label(n,gs.index(q)),q)
```
