```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k] = "1"

import time
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter
from math import gcd
import numpy as np
import networkx as nx

# Try signed color vectors as well as color mixtures. On a balanced
# tripartite support, a cell adjacent to just color c can use MINUS the
# c vector: its residuals to the support are then all 1/3. Deletion of
# a formerly present edge is accounted for explicitly in every Gram.
K = 60
SCALE = 3600
rng = np.random.default_rng(74631)
pairs = list(combinations(range(8),2))
ii,jj = np.triu_indices(8,1)
names = ("G^TmT[","GhNvS{")

def make_bank(A):
    mats = {}
    def add(H):  # H/K^2 is a rational PSD Gram
        E = np.maximum(H**2,(A*K*K+H)**2)
        M = (SCALE*(4*K**4-9*E))//K**4
        m = M.astype(np.int32)
        assert np.array_equal(m,M)
        mats[m.tobytes()] = m
    cc = [()]
    for i in range(8):
        cc = [c+(v,) for c in cc for v in range(min(3,max(c,default=-1)+2))]
    colors = np.array(cc)
    same = (colors[:,:,None]==colors[:,None,:]).astype(np.int64)
    e = A[ii,jj]
    cut = same[:,ii,jj].copy()
    cost = cut@e
    for s in same[cost<=cost.min()+2]:
        add(K*K*s-K*K//3)

    # Fit convex mixtures at typical weights, including fits constrained
    # to color all edges incident to a specified subset properly.
    for mask in range(256):
        touched = ((mask>>ii)|(mask>>jj))&1
        ids = np.flatnonzero(cut@(e*touched)==0)
        if not len(ids):
            continue
        ids = ids[cost[ids]<=cost[ids].min()+3]
        V = cut[ids].astype(float)
        for rep in range(100 if not mask else 7):
            w = np.exp(rng.uniform(-3,1,8)) if rep else np.ones(8)
            W = w[ii]*w[jj]
            b = e-1/3
            j = int(np.argmin(V@(W*(2*b+1))))
            q = V[j].copy()
            mix = np.zeros(len(ids))
            mix[j] = 1
            for _ in range(24):
                z = W*(b+q)
                j = int(np.argmin(V@z))
                u = V[j]-q
                den = (u*u)@W
                alpha = min(1.,max(0.,-(u@z)/den)) if den else 0
                if alpha<1e-8:
                    break
                q += alpha*u
                mix *= 1-alpha
                mix[j] += alpha
            raw = mix*K
            c = np.floor(raw).astype(int)
            left = K-int(c.sum())
            if left:
                c[np.argsort(c-raw)[:left]] += 1
            assert np.min(c)>=0 and c.sum()==K
            add(K*np.einsum("i,ijk->jk",c,same[ids])-K*K//3)

    simplex = np.eye(3)-np.ones((3,3))/3
    for mask in range(1,256):
        I = np.flatnonzero((mask>>np.arange(8))&1)
        G = A[np.ix_(I,I)]
        c = []
        for i in range(len(I)):
            for t in range(min(3,max(c,default=-1)+2)):
                if all(G[i,j]==(t!=c[j]) for j in range(i)):
                    c.append(t)
                    break
            else:
                break
        if len(c)!=len(I) or len(set(c))!=3:
            continue
        c = np.array(c)
        O = np.flatnonzero(~np.isin(np.arange(8),I))
        for rep in range(85):
            w = np.ones(8) if rep<5 else np.exp(rng.uniform(-2.2,2.2,8))
            X = np.empty((8,3))
            X[I] = simplex[c]
            for i in O:
                f = np.array([np.average(A[i,I[c==t]],weights=w[I[c==t]]) for t in range(3)])
                # Either project the actual adjacency profile or choose
                # an equilateral color missing from the neighborhood.
                absent = np.flatnonzero(f==0)
                assert len(absent)
                if rep==0 or (rep>=5 and rng.random()<.30):
                    X[i] = simplex[absent].mean(axis=0)
                elif rep==1 or (rep>=5 and rng.random()<.24):
                    X[i] = simplex[rng.choice(absent)]
                else:
                    t = 1 if rep==2 else (.75 if rep==3 else rng.choice([.5,.75,1]))
                    X[i] = -t*(f@simplex)
            Z = np.rint(K*X).astype(np.int64)
            add(Z@Z.T)

    for rep in range(850):
        w = np.exp(rng.uniform(-3.2,1.5,8)) if rep>=255 else np.where(
            ((rep+1)>>np.arange(8))&1,1.,.04)
        d = np.sqrt(w)
        lam,V = np.linalg.eigh(d[:,None]*A*d)
        Z = np.rint(K*(V*np.sqrt(np.maximum(-lam,0)))/d[:,None]).astype(np.int64)
        if np.max((Z*Z).sum(axis=1))<=3*K*K:
            add(Z@Z.T)
    return np.ascontiguousarray(np.array(list(mats.values())).transpose(1,2,0))

def search(name,seconds):
    g = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(g,dtype=np.int64)
    M = make_bank(A)
    N = M.shape[-1]
    ALL = (1<<N)-1
    pack = lambda x:int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
    print(name,"distinct deletion-robust margin matrices",N,flush=True)
    autos = [tuple(f[i] for i in range(8)) for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    seen = set()
    orders = []
    for p in permutations(range(8)):
        if p not in seen:
            orders.append(p)
            seen.update(tuple(f[i] for i in p) for f in autos)
    rng.shuffle(orders)
    def rays(p):
        return tuple(tuple(int(j in p[:k]) for j in range(8)) for k in range(1,9))
    @lru_cache(360)
    def row(r):
        return sum((v*M[i].astype(np.int64) for i,v in enumerate(r) if v))
    def dot(r,s):
        a = row(r)
        return sum(v*a[i] for i,v in enumerate(s) if v)
    @lru_cache(2048)
    def diagonal(r):
        z = dot(r,r)
        root = np.sqrt(np.maximum(z,0)).astype(np.int64)
        root = np.minimum(root,np.maximum(z,0)//np.maximum(root,1))
        return pack(z>=0),root
    @lru_cache(30000)
    def ab(r,s):
        z = dot(r,s)
        a,b = diagonal(r)[1],diagonal(s)[1]
        h = a*b
        # The masks use at most 1/7, 1/2, or all of each diagonal
        # allocation. All decisions use integers, even for zero diagonals.
        return pack(7*z>=-h),pack(2*z>=-h),pack(z>=-h),pack(z>=0)
    def classify(R,need_split):
        pool = ALL
        for r in R:
            pool &= diagonal(r)[0]
        if not pool:
            return False,None
        zs = [ab(*sorted((R[i],R[j]))) for i,j in pairs]
        small = half = full = pool
        for a,b,c,_ in zs:
            small &= a
            half &= b
            full &= c
        if small:
            return True,None
        # Allow more diagonal budget if the adverse-pair graph is sparse.
        for pool0,k in ((half,2),(full,1)):
            if not pool0:
                continue
            lim = pool0
            for i in range(8):
                once = twice = 0
                for pos,(j,l) in enumerate(pairs):
                    if i!=j and i!=l:
                        continue
                    bad = ~zs[pos][3] & lim
                    lim &= ~(bad & (twice if k==2 else once))
                    twice |= bad & once
                    once |= bad
                if not lim:
                    break
            if lim:
                return True,None
        if not need_split:
            return False,None
        # Evaluate a small selection of promising Grams; exact scaled
        # DD can use a different share of diagonal budget on every pair.
        cand = full or pool
        for z in sorted(zs,key=lambda t:(t[3]&cand).bit_count()):
            u = cand & z[3]
            if u.bit_count()>=12:
                cand = u
        idx = []
        while cand and len(idx)<36:
            v = cand&-cand
            idx.append(v.bit_length()-1)
            cand ^= v
        B = np.array(R,dtype=np.int64)
        C = B@M[:,:,idx].transpose(2,0,1).astype(np.int64)@B.T
        diag = np.diagonal(C,axis1=1,axis2=2)
        U = np.minimum(C,0)
        U[:,np.arange(8),np.arange(8)] = diag
        d = np.maximum(1,np.rint(50000/np.sqrt(np.maximum(1,diag)))).astype(np.int64)
        if np.any((np.einsum("bij,bj->bi",U,d)>=0).all(axis=1)):
            return True,None
        size = B.sum(axis=1)
        norm = B/size[:,None]
        delta = np.sum((norm[ii]-norm[jj])**2,axis=1)
        # Bisect where the best available robust Grams are weakest.
        danger = np.maximum(-C[:,ii,jj],0)/(size[ii]*size[jj])
        k = np.argmin(danger.sum(axis=1))
        return False,pairs[int(np.argmax(delta*(1+danger[k])))]
    todo = []
    for p in orders:
        if not classify(rays(p),False)[0]:
            todo.append(p)
    print("root-only closed orders",len(seen)-len(autos)*len(todo),"/ 40320",flush=True)
    stats = Counter()
    start = time.monotonic()
    def solve(R,depth):
        stats["nodes"] += 1
        ok,edge = classify(R,True)
        if ok:
            return True
        if depth>=13 or time.monotonic()-start>=seconds:
            return False
        if edge is None:
            B = np.array(R,dtype=float)
            B /= B.sum(axis=1)[:,None]
            edge = pairs[int(np.argmax(((B[ii]-B[jj])**2).sum(axis=1)))]
        i,j = edge
        s = tuple(x+y for x,y in zip(R[i],R[j]))
        h = gcd(*s)
        s = tuple(x//h for x in s)
        if sum(s)>220:
            return False
        for l in edge:
            if not solve(R[:l]+(s,)+R[l+1:],depth+1):
                return False
        return True
    missed = []
    tested = additional = 0
    for p in todo:
        if time.monotonic()-start>=seconds:
            break
        tested += 1
        if solve(rays(p),0):
            additional += 1
        else:
            missed.append(p)
    print("including adaptive cones:",40320-len(autos)*(len(todo)-additional),
          "/ 40320; tested difficult orbits",tested,"of",len(todo),
          "nodes",stats["nodes"],"first remaining",missed[:4],flush=True)

for name in names:
    search(name,71)
```
