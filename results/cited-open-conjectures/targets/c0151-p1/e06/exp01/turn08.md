```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
import numpy as np
import networkx as nx

# Pin the EDGES incident to the k largest cells, not the colors of the
# cells themselves. Every such incident margin is nonnegative, and the
# diagonal margin is zero. Decreasing all k masses to the (k+1)-st
# largest therefore only DECREASES the certified margin. After scaling,
# k+1 weights are now 1 and all other weights vary independently in [0,1].
# The margin is multi-affine: its exact minimum on a box is a corner.
K, D = 60, 128
ii,jj = np.triu_indices(8,1)
cc = [()]
for i in range(8):
    cc = [s+(v,) for s in cc for v in range(min(3,max(s,default=-1)+2))]
col = np.array(cc)
same = (col[:,ii]==col[:,jj]).astype(np.int64)
bits = np.array([1<<i for i in range(8)])
allorders = list(permutations(range(8)))

def run(name):
    g = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(g,dtype=np.int64)
    e = A[ii,jj]
    autos = [tuple(f[i] for i in range(8))
             for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    rng = np.random.default_rng(8328)
    @lru_cache(None)
    def canon(H,j):
        return min((tuple(sorted(f[i] for i in H)), f[j]) for f in autos)
    orders = allorders[:]
    firstfail = None

    for k,budget in ((3,36),(2,30),(1,25),(0,16)):
        if not orders:
            break
        start = time.monotonic()
        goals = {}
        for o in orders:
            key = canon(tuple(sorted(o[:k])),o[k])
            goals[key] = goals.get(key,0)+1
        groups = {}
        for H,j in goals:
            groups.setdefault(H,[]).append(j)
        solved = set()
        stats = Counter()
        for H,js in sorted(groups.items(),key=lambda z:-sum(goals[z[0],j] for j in z[1])):
            if time.monotonic()-start>=budget:
                break
            h = sum(1<<i for i in H)
            touched = ((h>>ii)|(h>>jj))&1
            V = same[same@(e*touched)==0]
            if not len(V):
                continue
            Vf = V.astype(float)
            bank = {tuple(v*K) for v in V}
            def fit(ids,w,steps=32):
                B = Vf[ids]
                W = w[ii]*w[jj]
                b = e-1/3
                t = int(np.argmin(B@(W*(2*b+1))))
                q = B[t].copy()
                mix = np.zeros(len(B))
                mix[t] = 1
                for _ in range(steps):
                    grad = W*(b+q)
                    t = int(np.argmin(B@grad))
                    z = B[t]-q
                    den = (z*z)@W
                    a = min(1.,max(0.,-(z@grad)/den)) if den else 0
                    if a<1e-8:
                        break
                    mix *= 1-a
                    mix[t] += a
                    q += a*z
                raw = K*mix
                nums = np.floor(raw).astype(np.int64)
                left = K-int(nums.sum())
                if left:
                    nums[np.argsort(nums-raw)[:left]] += 1
                assert nums.min()>=0 and nums.sum()==K
                bank.add(tuple(nums@V[ids]))
            allids = np.arange(len(V))
            for S in range(1,256):
                if S&h != h:
                    continue
                present = (S>>np.arange(8))&1
                w = np.where(present,1.,.04)
                fit(allids,w)
                inside = present[ii]*present[jj]
                for protected in (inside,np.maximum(present[ii],present[jj])):
                    ids = np.flatnonzero(V@(e*protected)==0)
                    if len(ids):
                        fit(ids,np.ones(8))
                        fit(ids,np.exp(rng.uniform(-1.5,1.5,8)))
            for _ in range(45):
                fit(allids,np.exp(rng.uniform(-2.5,1.5,8)))
            q = np.array(sorted(bank),dtype=np.int64)
            M = (4*K*K-(K*(3*e-1)+3*q)**2).T.copy()
            assert np.all(M[touched.astype(bool)]>=0)
            N = len(q)
            ALL = (1<<N)-1
            pack = lambda z:int.from_bytes(np.packbits(z,bitorder="little").tobytes(),"little")
            for pivot in js:
                if time.monotonic()-start>=budget:
                    break
                core = H+(pivot,)
                tail = tuple(i for i in range(8) if i not in core)
                dim = len(tail)
                @lru_cache(12000)
                def point(v):
                    w = np.full(8,D,dtype=np.int64)
                    w[list(tail)] = v
                    return (w[ii]*w[jj])@M
                @lru_cache(12000)
                def mask(v):
                    return pack(point(v)>=0)
                nodes = [0]
                def visit(lo,hi,depth):
                    nonlocal firstfail
                    nodes[0] += 1
                    ends = list(product(*zip(lo,hi)))
                    ms = [mask(v) for v in ends]
                    z = ALL
                    for a in ms:
                        z &= a
                    if z:
                        stats["single Gram boxes"] += 1
                        return True
                    if 0 in ms:
                        stats["corner not covered"] += 1
                        if firstfail is None:
                            w = [D]*8
                            for i,x in zip(tail,ends[ms.index(0)]):
                                w[i] = x
                            firstfail = w
                        return False
                    # A convex combination of two upper bounds is still
                    # an upper bound. Find the exact interval of mixing
                    # coefficients valid at ALL corners, via cross products.
                    F = np.array([point(v) for v in ends])
                    hits = (F>=0).sum(axis=0)
                    if hits.max()>=len(ends)-4:
                        for a in np.argsort(hits)[-6:][::-1]:
                            f = F[:,a]
                            bad = f<0
                            cand = np.flatnonzero((F[bad]>=0).all(axis=0))
                            if not len(cand):
                                continue
                            G = F[:,cand]
                            # Mixture (1-t)f+tG. Choose largest required
                            # lower endpoint using floats; verify the
                            # resulting numerator and denominator exactly.
                            top = -f[bad,None]
                            bot = G[bad]-f[bad,None]
                            ix = np.argmax(top/bot,axis=0)
                            u = top[ix,0]
                            d = bot[ix,np.arange(len(cand))]
                            # D<=128, K=60, 28 pairs. Use unbounded ints
                            # in the final sign check to exclude overflow.
                            pre = f[:,None]*(1-u/d)+G*(u/d)
                            for b in np.flatnonzero(pre.min(axis=0)>=-1e-5):
                                num,den = int(u[b]),int(d[b])
                                if all((den-num)*int(x)+num*int(y)>=0
                                       for x,y in zip(f,G[:,b])):
                                    stats["two Gram boxes"] += 1
                                    return True
                    if nodes[0]>=650 or depth>=22 or time.monotonic()-start>=budget:
                        return False
                    scores = []
                    for j in range(dim):
                        if hi[j]-lo[j]<2:
                            continue
                        bit = 1<<(dim-1-j)
                        face = [ALL,ALL]
                        for i,m in enumerate(ms):
                            face[bool(i&bit)] &= m
                        scores.append(((min(x.bit_count() for x in face),
                                        sum(x.bit_count() for x in face),
                                        hi[j]-lo[j]),j))
                    if not scores:
                        return False
                    j = max(scores)[1]
                    l,r = list(lo),list(hi)
                    l[j] = r[j] = (lo[j]+hi[j])//2
                    return visit(lo,tuple(r),depth+1) and visit(tuple(l),hi,depth+1)
                ok = visit((0,)*dim,(D,)*dim,0)
                stats["nodes"] += nodes[0]
                stats["tested"] += 1
                if ok:
                    solved.add((H,pivot))
                point.cache_clear()
                mask.cache_clear()
        orders = [o for o in orders if canon(tuple(sorted(o[:k])),o[k]) not in solved]
        print(name,"pin",k,"closed domains",len(solved),"/",len(goals),
              dict(stats),"remaining full orders",len(orders),flush=True)
    missing = sorted({min(tuple(f[i] for i in o) for f in autos) for o in orders})
    print(name,"EXACT total orders covered",40320-len(orders),"/ 40320",
          "remaining orbit representatives",len(missing),"examples",missing[:3],flush=True)

    if firstfail is not None:
        w = np.array(firstfail)
        keep = w>0
        w = w[keep]
        G = A[np.ix_(keep,keep)]
        r = max(map(len,nx.find_cliques(nx.from_numpy_array(G))))
        n = int(w.sum())
        d = np.sqrt(w/n)
        lam,U = np.linalg.eigh(d[:,None]*G*d)
        def gram(s):
            T = np.rint(1200*(U*np.sqrt(np.maximum(s*lam,0)))/d[:,None]).astype(np.int64)
            return (T@T.T).astype(object)
        W = np.outer(w,w).astype(object)
        X = gram(1)
        L,H2 = int((W*G*X).sum()),int((W*X**2).sum())
        low = Fraction(L**2,n*n*H2) if L>0 else Fraction(0)
        up = Fraction(int((W*(1200**2*G+gram(-1))**2).sum()),n*n*1200**4)
        print(name,"first missed corner weights",firstfail,"support omega",r,
              "exact s+/n² enclosure",str(low),str(up),
              "strict lower crossing",low>Fraction((r-1)**2,r*r),flush=True)
        if low>Fraction((r-1)**2,r*r):
            print("crossing support adjacency",G.tolist(),"weights",w.tolist(),
                  "integer PSD lower Gram",X.tolist(),"L,H2",L,H2,flush=True)

for name in ("G^TmT[","GhNvS{"):
    run(name)
```
