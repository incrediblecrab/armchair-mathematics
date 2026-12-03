```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import time
from itertools import combinations
from collections import Counter
from fractions import Fraction
import numpy as np
import networkx as nx

# Adaptive slices, starting from the WHOLE simplex, not 8! order cones.
# A slice has normalized rays r_i. C_ij is an integer lower bound for
# SCALE*r_i^T [4J-9(A+Y)^{entrywise 2}] r_j, robust to edge deletions.
# Bisecting a ray pair needs only floor-averages of already valid bounds.
SCALE = 36000
K = 300
rng = np.random.default_rng(14083)
sources = ("GF~nfK", "G^TmT[", "GhNvS{", "G@vnno")

def reduced(name):
    g = nx.from_graph6_bytes(name.encode())
    reps = {}
    for i in g:
        reps.setdefault(tuple(sorted(g[i])), i)
    return nx.to_numpy_array(g,nodelist=list(reps.values()),dtype=np.int64)

def make_bank(A):
    n = len(A)
    masks = set()
    bank = []
    def add(M):
        m = M.astype(np.int32)
        key = m.tobytes()
        if key not in masks:
            masks.add(key)
            bank.append(m)
    # Exact mixtures of (scaled) pure color Grams. Keeping just the best
    # few colorings is a speed choice, never an assumption on the graph.
    cc = [()]
    for i in range(n):
        cc = [c+(j,) for c in cc for j in range(min(3,max(c,default=-1)+2))]
    colors = np.array(cc)
    eq = colors[:,:,None]==colors[:,None,:]
    defect = (eq*A).sum(axis=(1,2))//2
    keep = np.flatnonzero(defect<=defect.min()+2)
    for idx in keep:
        Y3 = 3*eq[idx].astype(np.int64)-1
        add(SCALE*(4-(3*A+Y3)**2))
        if defect[idx]<=defect.min()+1:
            for t in (2,3):
                add((SCALE*(4*16-(12*A+t*Y3)**2))//16)
    for _ in range(220):
        ids = rng.choice(keep,3,replace=True)
        Y3 = 3*eq[ids].sum(axis=0)-3
        add((SCALE*(36-(9*A+Y3)**2))//9)
    # Negative spectral projections at representative weights, rounded
    # via an integer Gram factor. No floating inequality is certified.
    def project(w):
        s = np.sqrt(w)
        lam,V = np.linalg.eigh(s[:,None]*A*s)
        X = (V*np.sqrt(np.maximum(-lam,0))) / s[:,None]
        T = np.rint(K*X).astype(np.int64)
        if np.max((T*T).sum(axis=1))>4*K*K:
            return
        Y = T@T.T
        E = np.maximum(Y**2,(A*K*K+Y)**2)
        add((SCALE*(4*K**4-9*E))//K**4)
    for S in range(1,1<<n):
        w = np.array([1 if S>>i&1 else .08 for i in range(n)])
        project(w)
    for _ in range(270):
        project(np.exp(rng.uniform(-3,1,n)))
    return np.ascontiguousarray(np.array(bank).transpose(1,2,0))

def search(A, budget):
    n = len(A)
    C0 = make_bank(A)
    N = C0.shape[-1]
    ii,jj = np.triu_indices(n,1)
    diag = np.arange(n)
    start = time.monotonic()
    stats = Counter()
    leaves = Counter()
    worst = [None]
    def visit(C,R,depth):
        stats["nodes"] += 1
        stats["maxdepth"] = max(stats["maxdepth"],depth)
        # Discard only on an exact copositivity bound. First test
        # entrywise nonnegativity, then unscaled diagonal dominance.
        gooddiag = np.min(C[diag,diag],axis=0)>=0
        ids = np.flatnonzero(gooddiag)
        if len(ids):
            T = C[:,:,ids]
            if np.any(np.min(T,axis=(0,1))>=0):
                stats["entrywise"] += 1
                return
            z = T[diag,diag] + np.minimum(T,0).sum(axis=1)
            if np.any(np.min(z,axis=0)>=0):
                stats["DD"] += 1
                return
            # Propose diagonal scalings on the best 12 candidates.
            # Z d >= 0 checked with int64; d is strictly positive.
            score = np.min(z,axis=0)
            for k in np.argsort(score)[-12:]:
                Z = np.minimum(T[:,:,k],0).astype(np.int64)
                Z[diag,diag] = T[diag,diag,k]
                pos = Z.diagonal()>0
                if np.any(Z[~pos]<0) or not np.any(pos):
                    continue
                try:
                    v = np.linalg.solve(Z[np.ix_(pos,pos)].astype(float),np.ones(pos.sum()))
                except np.linalg.LinAlgError:
                    continue
                if np.all(v>0):
                    d = np.ones(n,dtype=np.int64)
                    d[pos] = np.maximum(1,np.rint(1024*v/v.max())).astype(np.int64)
                    if np.all(Z@d>=0):
                        stats["scaled DD"] += 1
                        return
        if depth>=47 or time.monotonic()-start>=budget:
            leaves[depth] += 1
            if worst[0] is None:
                worst[0] = R.copy()
            return
        # Select a split using incompatibility of Gram certificates.
        # Each ray or ray pair votes against Grams that it rules out.
        # A long edge shared by two incompatible endpoints is preferred.
        D = C[diag,diag].astype(float)/SCALE
        P = C[ii,jj].astype(float)/SCALE
        neg = np.maximum(0,-P-np.sqrt(np.maximum(D[ii],0)*np.maximum(D[jj],0)))
        vbad = np.maximum(0,-D)
        loss = np.sum(neg,axis=0)+2*np.sum(vbad,axis=0)
        elite = np.argsort(loss)[:min(32,N)]
        dist = ((R[ii]-R[jj])**2).sum(axis=1)
        votes = np.mean(neg[:,elite]+.65*(vbad[ii][:,elite]+vbad[jj][:,elite]),axis=1)
        pick = np.argmax(dist*(.03+votes))
        i,j = int(ii[pick]),int(jj[pick])
        # Arithmetic is bounded since C is a convex average of original
        # int32 margins of magnitude < 9e6; all sums here fit int32.
        cross = (C[i]+C[j])//2
        mid = (C[i,i]+C[j,j]+2*C[i,j])//4
        rm = (R[i]+R[j])*.5
        for t in (i,j):
            H = C.copy()
            H[t] = cross
            H[:,t] = cross
            H[t,t] = mid
            B = R.copy()
            B[t] = rm
            visit(H,B,depth+1)
    visit(C0,np.eye(n),0)
    unresolved_volume = sum((Fraction(k,2**d) for d,k in leaves.items()),Fraction(0))
    print("bank",N,"stats",dict(stats),"unresolved volume fraction",str(unresolved_volume),
          "whole simplex",not leaves,flush=True)
    if worst[0] is not None:
        w = worst[0].mean(axis=0)
        # Exact two-sided witnesses at a reproducible nearby integer point.
        wi = np.maximum(1,np.rint(10000*w)).astype(np.int64)
        s = np.sqrt(wi/wi.sum())
        lam,V = np.linalg.eigh(s[:,None]*A*s)
        def gram(sign):
            B = np.rint(K*(V*np.sqrt(np.maximum(sign*lam,0)))/s[:,None]).astype(np.int64)
            return (B@B.T).astype(object)
        H = gram(1)
        J = gram(-1)
        W = np.outer(wi,wi).astype(object)
        L = int((W*A*H).sum())
        F2 = int((W*H**2).sum())
        N2 = int(wi.sum())**2
        up = Fraction(int((W*(K*K*A+J)**2).sum()),N2*K**4)
        lo = Fraction(L**2,N2*F2) if L>0 else Fraction(0)
        print("  unresolved cell centroid, rounded masses",wi.tolist(),
              "exact normalized s+ enclosure",str(lo),str(up),flush=True)

for name in sources:
    A = reduced(name)
    print("source",name,"reduced adjacency rows",
          [sum(int(v)<<j for j,v in enumerate(row)) for row in A],flush=True)
    search(A,52)
```
