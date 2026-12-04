```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools
from fractions import Fraction as F
from math import isqrt
import numpy as np

# Expose a dense LP face rather than repeatedly optimizing at the R=0 pair.
# With w^- = 0, the pair ternaries imply 2 sum(w^+) <= (k-1) tr(R).
# Equality forces 2R_ij = p_i+p_j for all i,j, p_i=R_ii. Sort p.
# For d with more pluses than minuses, the hardest test has L+1 pluses
# on the smallest p and L minuses on the largest p, L=floor((k-1)/2).
# Saturate that inequality on each two-level profile with level difference 1.
def profile(k, j):
    L = (k-1)//2
    a = min(L, k-j) - max(0, L+1-j)
    return np.array([a]*j + [a+1]*(k-j), dtype=np.int64)

def matrix(p):
    k = len(p)
    i,j = np.triu_indices(k, 1)
    R = p[:,None] + p[None,:]
    G = np.zeros((k,len(i)), dtype=np.int64)
    G[i,np.arange(len(i))] = R[i,j]
    G[j,np.arange(len(i))] = -R[i,j]
    return np.block([[R,G],[G.T,np.zeros((len(i),len(i)), dtype=np.int64)]])

def sphere(a,b):
    a,b = F(a),F(b)
    h = 1+a*a+b*b
    return ((2-h)/h, 2*a/h, 2*b/h)

def unit(X):
    n = np.linalg.norm(X,axis=-1,keepdims=True)
    return np.divide(X, n, out=np.broadcast_to([1.,0.,0.],X.shape).copy(),
                     where=n>1e-18)

def optimize(M,k,w,seed):
    # Optimize the actual bipartite setting vectors at fixed W, not just
    # their Gram relaxation. Include starts on distinct classical faces.
    rng = np.random.default_rng(seed)
    N = len(M)
    runs = 12
    V = unit(rng.normal(size=(runs,N,3)))
    i,j = np.triu_indices(k,1)
    for h in range(3,runs):
        t = rng.choice([-1.,1.],k) if h%3 else np.ones(k)
        s = t.copy()
        if h%3 == 2:
            plus,minus = np.flatnonzero(t==1),np.flatnonzero(t==-1)
            if len(plus) and len(minus):
                s[rng.choice(plus)] *= -1
                s[rng.choice(minus)] *= -1
        radius = max(w[1:]) * (0.25,1.,2.)[h%3]
        V[h,:k,0] = t
        V[h,:k,1:] *= radius
        V[h,:k] = unit(V[h,:k])
        delta = s[i]-s[j]
        V[h,k:][delta!=0] = np.sign(delta[delta!=0])[:,None]*[1.,0.,0.]
    for _ in range(320):
        U = unit((M @ V)*w)
        V = unit((M.T @ U)*w)
    U = unit((M @ V)*w)
    H = U.transpose(0,2,1) @ (M @ V)
    return U,V,H

def rational_row(x):
    # Use a chart whose denominator stays >=1, including at the negative pole.
    a = int(np.argmax(np.abs(x)))
    b,c = [i for i in range(3) if i!=a]
    sign = 1 if x[a]>=0 else -1
    n = 2**18
    y,z = [F(round(n*x[h]/(1+abs(x[a]))),n) for h in (b,c)]
    t = sphere(y,z)
    row = [None]*3
    row[a],row[b],row[c] = sign*t[0],t[1],t[2]
    assert sum(v*v for v in row)==1
    return tuple(row)

Q = 2**42
def interval(x):
    return x.numerator*Q//x.denominator, -((-x.numerator*Q)//x.denominator)

def exact_at_rounded(M,B,U,V,W):
    U,V = list(map(rational_row,U)),list(map(rational_row,V))
    # Outward-round every rational matrix-entry contribution before adding.
    X = [[0]*3 for _ in range(3)]
    Y = [[0]*3 for _ in range(3)]
    for i,j in zip(*np.nonzero(M)):
        t = F(int(M[i,j]),B)
        for a,b in itertools.product(range(3),repeat=2):
            lo,hi = interval(t*U[i][a]*V[j][b])
            X[a][b] += lo
            Y[a][b] += hi
    L = sum(min(W[a]*X[a][a],W[a]*Y[a][a]) for a in range(3))/Q
    H = sum(max(W[a]*X[a][a],W[a]*Y[a][a]) for a in range(3))/Q
    low2 = high2 = 0
    for a,b in itertools.product(range(3),repeat=2):
        x,y = X[a][b],Y[a][b]
        low2 += (0 if x<=0<=y else min(x*x,y*y))
        high2 += max(x*x,y*y)
    return L,H,F(low2,Q*Q),F(high2,Q*Q)

Ws = [sphere(F(1,3),0), sphere(F(1,4),F(1,8)), sphere(F(1,10),0),
      sphere(F(1,12),F(1,24)), sphere(F(1,40),F(1,80))]
best_all = None
for k in range(5,10):
    D = np.array(list(itertools.product((-1,0,1),repeat=k)), dtype=np.int64)
    records = []
    for j in range(1,k):
        p = profile(k,j)
        M = matrix(p)
        B = int(2*k*sum(p))
        R = M[:k,:k]
        values = np.sum((D @ R)*D,axis=1)
        assert values.min()==0 and B==np.trace(R)+2*np.sum(np.triu(R,1))
        q = np.zeros(k, dtype=np.int64)
        q[0],q[-1] = p[0]+2,-p[0]-1
        assert q @ R @ q == -2
        for wi,W in enumerate(Ws):
            w = np.array(list(map(float,W)))
            seed = 261124604+10000*k+100*j+wi
            U,V,H = optimize(M.astype(float)/B,k,w,seed)
            P = H.diagonal(axis1=1,axis2=2) @ w
            r = int(np.argmax(P))
            gain = (P[r]-w[0])/(1-w[0])
            rec = (gain,k,j,wi,r,seed,float(P[r]),U[r].copy(),V[r].copy())
            records.append(rec)
    best = max(records,key=lambda z:z[0])
    gain,_,j,wi,r,seed,P,U,V = best
    p = profile(k,j)
    M = matrix(p)
    B = int(2*k*sum(p))
    W = Ws[wi]
    lo,hi,l2,h2 = exact_at_rounded(M,B,U,V,W)
    print("k",k,"indefinite profiles",k-1,"starts",len(records)*12,
          "profile(low count,levels)",(j,int(p[0]),int(p[-1])),
          "W",tuple(map(str,W)),"seed,run",(seed,r),
          "normalized gain (1 means violation threshold)",
          (str((lo-W[0])/(1-W[0])),str((hi-W[0])/(1-W[0]))),
          "exact bounds on 1-Frob^2",(str(1-h2),str(1-l2)),flush=True)
    print("best projected gain by W",
          [round(max(x[0] for x in records if x[3]==wi),8) for wi in range(len(Ws))],
          flush=True)
    if best_all is None or gain>best_all[0]:
        best_all = best
    if l2>1 or lo>1:
        print("STRICT: rational full U,V via rational_row:",
              list(map(rational_row,U)),list(map(rational_row,V)),flush=True)
        break
```
