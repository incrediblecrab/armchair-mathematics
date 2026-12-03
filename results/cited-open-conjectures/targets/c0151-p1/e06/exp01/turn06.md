```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import time
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np
import networkx as nx

# For a mixture of pure three-color Grams, Y_ii=2/3 EXACTLY.
# Consequently the homogeneous margin has zero diagonal and is affine
# in each weight separately. Use the four largest cells in order and
# keep the four smaller weights in a box. Only 16 box corners matter,
# even with arbitrary, unbounded gaps among the four largest weights.
rng = np.random.default_rng(625804)
K = 60
D = 128
ii,jj = np.triu_indices(8,1)
names = ("G^TmT[","GhNvS{")

def bank(A):
    cc = [()]
    for i in range(8):
        cc = [s+(c,) for s in cc for c in range(min(3,max(s,default=-1)+2))]
    colors = np.array(cc)
    same = (colors[:,ii]==colors[:,jj]).astype(np.int64)
    e = A[ii,jj]
    defects = same@e
    grams = {}
    def add(v):
        v = np.asarray(v,dtype=np.int64)
        grams[v.tobytes()] = v
    for v in same[defects<=defects.min()+3]:
        add(K*v)

    # Fit convex mixtures at representative weights, sometimes pinning
    # every edge incident to a leading set to be properly colored.
    # Rounding the mixing coefficients, not the Gram entries, preserves
    # PSD, all forced zero probabilities, and the zero margin diagonal.
    for S in range(256):
        touch = np.array([bool((S>>i&1) or (S>>j&1)) for i,j in zip(ii,jj)])
        eligible = np.flatnonzero((same@(e*touch))==0)
        if not len(eligible):
            continue
        d = defects[eligible]
        eligible = eligible[d<=d.min()+3]
        V = same[eligible].astype(float)
        for t in range(12 if S else 220):
            w = np.exp(rng.uniform(-2.6,1,8)) if t else np.ones(8)
            W = w[ii]*w[jj]
            b = e-1/3
            j = int(np.argmin(V@(W*(2*b+1))))
            q = V[j].copy()
            mix = np.zeros(len(V))
            mix[j] = 1.
            for step in range(32):
                z = W*(b+q)
                j = int(np.argmin(V@z))
                u = V[j]-q
                den = (u*u)@W
                if den<=0:
                    break
                alpha = min(1.,max(0.,-(u@z)/den))
                if alpha<1e-8:
                    break
                q += alpha*u
                mix *= 1-alpha
                mix[j] += alpha
            raw = mix*K
            c = np.floor(raw).astype(np.int64)
            left = K-int(c.sum())
            if left:
                c[np.argsort(c-raw)[:left]] += 1
            assert np.all(c>=0) and c.sum()==K
            add(c@same[eligible])
        if len(eligible)<=20:
            for i,j in combinations(eligible,2):
                for a in (15,30,45):
                    add(a*same[i]+(K-a)*same[j])
    p = np.array(list(grams.values()))
    m = 4*K*K-(K*(3*e-1)+3*p)**2
    M = np.zeros((8,8,len(m)),dtype=np.int32)
    M[ii,jj] = M[jj,ii] = m.T
    assert np.all(M[np.arange(8),np.arange(8)]==0)
    # Y>=-1/3: deleting any individual edge can only improve this bound.
    return M

def search(name,seconds):
    g = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(g,dtype=np.int64)
    M = bank(A)
    N = M.shape[-1]
    autos = [tuple(f[i] for i in range(8))
             for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    orders = [o for o in permutations(range(8),4)
              if all(o<=tuple(f[i] for i in o) for f in autos)]
    rng.shuffle(orders)
    print(name,"rational Gram bank",N,"inequivalent top-four prefixes",len(orders),flush=True)
    pack = lambda b: int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
    stats = Counter()
    examples = []
    start = time.monotonic()
    for no,o in enumerate(orders):
        if time.monotonic()-start>=seconds:
            break
        tail = tuple(i for i in range(8) if i not in o)
        # w = x1 P1+x2 P2+x3 P3 + t V; x,t >=0.  P_i are prefix
        # indicators, V is 1 on the leading four, and in [0,1] elsewhere.
        # For a fixed corner the resulting 4x4 quadratic form need only
        # be copositive. Different corners may use different DD scalings
        # but the SAME Gram must pass every corner of a discarded box.
        P = np.zeros((3,8),dtype=np.int64)
        for i in range(3):
            P[i,list(o[:i+1])] = 1
        PM = (P@M.reshape(8,-1)).reshape(3,8,N)
        C = np.einsum("ijn,kj->ikn",PM,P)
        eligible = np.all(C[np.arange(3),np.arange(3)]>=0,axis=0)
        # A zero diagonal cannot have a negative off-diagonal entry.
        for i,j in combinations(range(3),2):
            eligible &= (C[i,j]>=0)|((C[i,i]>0)&(C[j,j]>0))
        ids = np.flatnonzero(eligible)
        if not len(ids):
            stats["no prefix certificate"] += 1
            continue
        C = np.ascontiguousarray(C[:,:,ids])
        PM = np.ascontiguousarray(PM[:,:,ids])
        MI = np.ascontiguousarray(M[ii,jj][:,ids],dtype=np.int64)
        @lru_cache(None)
        def corner(values):
            w = np.full(8,D,dtype=np.int64)
            w[list(tail)] = values
            # The fourth ray is represented at denominator D, the first
            # three are integral. Independent positive rescaling of the
            # four variables does not change copositivity.
            Q = np.empty((4,4,len(ids)),dtype=np.int64)
            Q[:3,:3] = C
            Q[3,:3] = Q[:3,3] = np.einsum("ijn,j->in",PM,w)
            Q[3,3] = (2*w[ii]*w[jj])@MI
            d = Q[np.arange(4),np.arange(4)]
            ok = np.min(Q,axis=(0,1))>=0
            can = (np.min(d,axis=0)>=0)&~ok
            for i,j in combinations(range(4),2):
                can &= (Q[i,j]>=0)|((d[i]>0)&(d[j]>0))
            ix = np.flatnonzero(can)
            if len(ix):
                Z = np.minimum(Q[:,:,ix],0)
                Z[np.arange(4),np.arange(4)] = d[:,ix]
                # Floating point only proposes a positive integer scaling.
                # Integer Z b >= 0 certifies PSD of the symmetric
                # Z-matrix by scaled diagonal dominance.
                b = np.maximum(1,np.rint(200000/np.sqrt(np.maximum(1,d[:,ix])))).astype(np.int64)
                ok[ix] = (np.einsum("ijk,jk->ik",Z,b)>=0).all(axis=0)
            return pack(ok)

        cache = {}
        def visit(lo,hi,depth):
            stats["boxes"] += 1
            ends = list(product(*zip(lo,hi)))
            masks = [corner(v) for v in ends]
            common = masks[0]
            for z in masks[1:]:
                common &= z
            if common:
                stats["closed boxes"] += 1
                return True
            if not all(masks):
                stats["bank misses a corner"] += 1
                if len(examples)<3:
                    examples.append((o,tail,ends[masks.index(0)]))
                return False
            if depth>=14 or time.monotonic()-start>=seconds:
                stats["split limit"] += 1
                return False
            # Split the coordinate that best separates incompatible
            # certificates at opposite corners. No heuristic rejection.
            scores = []
            for j in range(4):
                if hi[j]-lo[j]<2:
                    continue
                b = 1<<(3-j)
                face = []
                for side in (0,b):
                    pool = (1<<len(ids))-1
                    for i,z in enumerate(masks):
                        if (i&b)==side:
                            pool &= z
                    face.append(pool.bit_count())
                scores.append(((min(face),sum(face),hi[j]-lo[j]),j))
            if not scores:
                return False
            j = max(scores)[1]
            mid = (lo[j]+hi[j])//2
            L,H = list(lo),list(hi)
            L[j] = H[j] = mid
            return visit(lo,tuple(H),depth+1) and visit(tuple(L),hi,depth+1)
        good = visit((0,)*4,(D,)*4,0)
        stats["tested prefixes"] += 1
        stats["whole prefixes"] += int(good)
        if good and corner.cache_info().currsize==16:
            stats["without subdivision"] += 1
        corner.cache_clear()
    # The action on a four-prefix need not be free; do not multiply counts
    # by the group order. Report the exact orbits actually certified.
    print(name,dict(stats),"of",len(orders),"prefix orbits",
          "first unresolved (top four,tail,tail numerators /128)",examples,flush=True)

for name in names:
    search(name,107)
```
