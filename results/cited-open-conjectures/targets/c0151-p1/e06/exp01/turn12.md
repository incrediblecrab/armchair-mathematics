```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np
import networkx as nx
from scipy.optimize import linprog

# Cover only the top-pair orbits not already closed in turn 10.
# Write w_p=1, w_h=1/t, 0<=t<=1, and all other w_i in [0,1].
# With constant Gram diagonal 2/3 the margin divided by w_h is
# multi-affine in these eight bounded variables, INCLUDING t. Thus
# no coloring constraint need be imposed on any edge incident to h.
goals = {
    "H@Q}~Zr": [(0,1),(0,5),(1,0),(1,4),(1,5),(1,6),(1,8),
                (5,0),(5,1),(5,4),(5,6),(5,8)],
    "H@UmfB~": [(0,8),(8,0)],
    "H@Um~Zr": [(0,1),(0,4),(0,5),(0,6),(0,7),(0,8),
                (4,0),(4,1),(4,5),(4,6),(4,7),(4,8),
                (6,4),(6,7),(6,8),(8,0),(8,4),(8,6)],
    "H@U}vZr": [(5,7),(7,5),(7,8)]
}
ii,jj = np.triu_indices(9,1)
K,D,S = 120,32,14400
rng = np.random.default_rng(128377)
cc = [()]
for i in range(9):
    cc = [s+(j,) for s in cc for j in range(min(3,max(s,default=-1)+2))]
color = np.array(cc)
same = (color[:,ii]==color[:,jj]).astype(np.int64)
simplex = np.eye(3)-np.ones((3,3))/3

def bank(A):
    e = A[ii,jj]
    out = {}
    def add(H):
        # H is the off-diagonal of K^2 Y. Crucially, allow either sign,
        # and majorize *both* states of each edge in the saturation.
        J = np.maximum(H**2,(K*K*e+H)**2)
        f = (S*(4*K**4-9*J))//K**4
        out[f.tobytes()] = f
    def vectors(X):
        Z = np.rint(K*X).astype(np.int64)
        # Exact projection into the ball is unnecessary: shrink only
        # overflowing rows, then explicitly check their squared lengths.
        for j in np.flatnonzero((Z*Z).sum(axis=1)>2*K*K//3):
            Z[j] = np.trunc(Z[j]*np.sqrt((2*K*K/3)/(Z[j]@Z[j]))).astype(int)
        assert np.all((Z*Z).sum(axis=1)<=2*K*K//3)
        # Add a nonnegative private diagonal to make Y_ii=2/3 exactly.
        add((Z@Z.T)[ii,jj])
    cost = same@e
    for v in same[cost<=cost.min()+2]:
        add(K*K*v-K*K//3)
    for h in range(-1,9):
        I = np.arange(len(same)) if h<0 else np.flatnonzero(
            same@(e*((ii==h)|(jj==h)))==0)
        I = I[cost[I]<=cost[I].min()+3]
        V = same[I].astype(float)
        for rep in range(90):
            w = np.exp(rng.uniform(-3,2,9))
            W = w[ii]*w[jj]
            b = e-1/3
            j = int(np.argmin(V@(W*(2*b+1))))
            q = V[j].copy()
            mix = np.zeros(len(V))
            mix[j] = 1
            for _ in range(25):
                z = W*(b+q)
                j = int(np.argmin(V@z))
                u = V[j]-q
                den = (u*u)@W
                a = np.clip(-(u@z)/den,0,1) if den else 0
                if a<1e-8:
                    break
                mix *= 1-a
                mix[j] += a
                q += a*u
            raw = K*mix
            c = np.floor(raw).astype(int)
            left = K-int(c.sum())
            if left:
                c[np.argsort(c-raw)[:left]] += 1
            assert np.min(c)>=0 and c.sum()==K
            add(K*(c@same[I])-K*K//3)
    for mask in range(1,512):
        I = np.flatnonzero((mask>>np.arange(9))&1)
        a = A[np.ix_(I,I)]
        _,c = np.unique(a,axis=0,return_inverse=True)
        if c.max()>2 or not np.array_equal(a,c[:,None]!=c):
            continue
        O = np.flatnonzero(~np.isin(np.arange(9),I))
        for rep in range(39):
            X = np.zeros((9,3))
            X[I] = simplex[c]
            w = np.ones(9) if rep<8 else np.exp(rng.uniform(-2,2,9))
            for i in O:
                f = np.array([np.average(A[i,I[c==k]],weights=w[I[c==k]])
                              if np.any(c==k) else 0 for k in range(3)])
                absent = np.flatnonzero(f==0)
                if rep==0 or (rep>=8 and rng.random()<.25):
                    X[i] = simplex[absent].mean(axis=0)
                elif rep==1 or (rep>=8 and rng.random()<.22):
                    X[i] = simplex[rng.choice(absent)]
                else:
                    X[i] = -(f@simplex)*([.5,.75,1,1.25][rep%4])
                    norm = np.linalg.norm(X[i])
                    if norm>np.sqrt(2/3):
                        X[i] *= np.sqrt(2/3)/norm
            vectors(X)
    for rep in range(1000):
        w = (np.where(((rep+1)>>np.arange(9))&1,1.,.04) if rep<511
             else np.exp(rng.uniform(-3,2,9)))
        d = np.sqrt(w)
        lam,V = np.linalg.eigh(d[:,None]*A*d)
        X = V*np.sqrt(np.maximum(-lam,0))/d[:,None]
        X /= np.maximum(1,np.linalg.norm(X,axis=1)/np.sqrt(2/3))[:,None]
        vectors(X)
    return np.array(list(out.values()),dtype=np.float64).T.copy()

def run(name,go,budget):
    g = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(g,dtype=np.int64)
    F = bank(A)
    assert abs(F).max()<=21*S
    autos = [tuple(f[i] for i in range(9))
             for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    prior = 72-sum(len({(f[h],f[j]) for f in autos}) for h,j in go)
    stats = Counter()
    failures = []
    end = time.monotonic()+budget
    for num,(h,j) in enumerate(go):
        now = time.monotonic()
        limit = now+(end-now)/(len(go)-num)
        tail = tuple(i for i in range(9) if i not in (h,j))
        inc = (ii==h)|(jj==h)
        others = np.where(ii==h,jj,ii)
        cache = {}
        def coeff(x):
            w = np.full(9,D,dtype=np.int64)
            w[list(tail)] = x[1:]
            return np.where(inc,D*D*w[others],x[0]*w[ii]*w[jj])
        def masks(ends):
            news = [x for x in ends if x not in cache]
            if news:
                W = np.array([coeff(x) for x in news])
                # This floating matmul is itself integer-exact: integer
                # inputs and sum of absolute products < 36 D^3 21 S < 2^53.
                Z = W.astype(float)@F
                packed = np.packbits(Z>=0,axis=1,bitorder="little")
                for x,b in zip(news,packed):
                    cache[x] = int.from_bytes(b.tobytes(),"little")
            return [cache[x] for x in ends]
        saved = []
        first = []
        def visit(lo,hi,depth):
            stats["boxes"] += 1
            ends = list(product(*zip(lo,hi)))
            W = np.array([coeff(x) for x in ends],dtype=np.int64)
            if any(np.min(W@f)>=0 for f in saved[-40:]):
                stats["reuse"] += 1
                return True
            ms = masks(ends)
            z = ms[0]
            for a in ms[1:]:
                z &= a
            if z:
                stats["one Gram"] += 1
                return True
            if all(ms):
                # Search for a common convex combination of margin
                # matrices. Jensen gives at least as good a single PSD
                # matrix. First shortlist by the *normalized* worst
                # corner slack, then add specialists for those corners.
                T = W.astype(float)@F
                T /= np.maximum(1,W.sum(axis=1))[:,None]*S
                worst = np.min(T,axis=0)
                ids = np.argsort(worst)[-36:].tolist()
                v = np.min(T[:,ids[-1]:],axis=1)
                critical = np.argsort(v)[:16]
                for q in critical:
                    ids.extend(np.argpartition(T[q]+.5*worst,-3)[-3:].tolist())
                ids = np.unique(ids)
                B = T[:,ids]
                p = len(ids)
                sol = linprog(np.r_[np.zeros(p),-1.],
                              A_ub=np.column_stack((-B,np.ones(len(B)))),
                              b_ub=np.zeros(len(B)),A_eq=np.r_[np.ones(p),0.][None,:],
                              b_eq=[1.],bounds=[(0,1)]*p+[(-10,.01)],method="highs")
                stats["LPs"] += 1
                if sol.success and sol.x[-1]>=-1e-9:
                    raw = 24000*np.maximum(0,sol.x[:-1])
                    raw *= 24000/raw.sum()
                    c = np.floor(raw).astype(np.int64)
                    left = 24000-int(c.sum())
                    if left:
                        c[np.argsort(c-raw)[:left]] += 1
                    assert np.min(c)>=0 and c.sum()==24000
                    f = F[:,ids].astype(np.int64)@c
                    # Absolute partial sums < 36*32^3*21*14400*24000.
                    if np.min(W@f)>=0:
                        saved.append(f)
                        stats["mixed Grams"] += 1
                        return True
            if depth>=27 or not all(ms) or time.monotonic()>=limit:
                if not first:
                    first.append((lo,hi))
                return False
            choices = []
            for t in range(8):
                if hi[t]-lo[t]<2:
                    continue
                b = 1<<(7-t)
                p = [-1,-1]
                for k,v in enumerate(ms):
                    p[bool(k&b)] &= v
                a,c = [x.bit_count() for x in p]
                choices.append(((min(a,c),a+c,(hi[t]-lo[t])*(1.15 if not t else 1)),t))
            if not choices:
                return False
            t = max(choices)[1]
            l,r = list(lo),list(hi)
            l[t] = r[t] = (lo[t]+hi[t])//2
            return visit(lo,tuple(r),depth+1) and visit(tuple(l),hi,depth+1)
        if visit((0,)*8,(D,)*8,0):
            prior += len({(f[h],f[j]) for f in autos})
        else:
            failures.append((h,j))
    print(name,"bank",F.shape[1],"cumulative top-pair coverage",prior,"/ 72",
          "still open",failures,dict(stats),flush=True)

for name,go in goals.items():
    run(name,go,13+4*min(len(go),10))
```
