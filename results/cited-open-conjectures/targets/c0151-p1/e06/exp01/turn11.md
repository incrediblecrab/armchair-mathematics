```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import time
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
import numpy as np
import networkx as nx
from scipy.optimize import linprog

# Normalize ONLY the maximum weight to 1. No edge incident to this
# vertex is pinned. In particular a runner-up comparable in weight need
# not be treated as though the maximum could independently go to infinity.
n, D, K = 9, 64, 60060
ii,jj = np.triu_indices(n,1)
cc = [()]
for i in range(n):
    cc = [s+(v,) for s in cc for v in range(min(3,max(s,default=-1)+2))]
col = np.array(cc)
same = (col[:,ii]==col[:,jj]).astype(np.int64)
names = ("H@Q}~Zr","H@UmfB~","H@Um~Zr","H@U}vZr")

def run(name, budget):
    start = time.monotonic()
    rng = np.random.default_rng(11634)
    g = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(g,dtype=np.int64)
    e = A[ii,jj]
    autos = [tuple(f[i] for i in range(n))
             for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    # List complete tripartite induced supports, including arbitrarily
    # unequal part sizes. A box can meet a balanced blow-up of such a
    # support in its INTERIOR even if none of its corners is balanced.
    parts = []
    for S in range(1,1<<n):
        I = [i for i in range(n) if S>>i&1]
        a = A[np.ix_(I,I)]
        _,c = np.unique(a,axis=0,return_inverse=True)
        if c.max()!=2 or not np.array_equal(a,c[:,None]!=c):
            continue
        masks = tuple(sum(1<<j for j,t in zip(I,c) if t==k) for k in range(3))
        edge_mask = sum(1<<int(b) for b in np.flatnonzero(e*((S>>ii)&1)*((S>>jj)&1)))
        parts.append((S,masks,edge_mask))

    @lru_cache(12000)
    def candidates(E):
        idx = [j for j in range(len(e)) if E>>j&1]
        return np.flatnonzero(~same[:,idx].any(axis=1)) if idx else np.arange(len(same))

    def constraints(lo,hi):
        forced = 0
        positive = sum(1<<i for i,l in enumerate(lo) if l)
        ls,us = {},{}
        def sums(s):
            if s not in ls:
                ls[s] = sum(v for i,v in enumerate(lo) if s>>i&1)
                us[s] = sum(v for i,v in enumerate(hi) if s>>i&1)
            return ls[s],us[s]
        for S,p,b in parts:
            if positive & ~S:
                continue
            bounds = [sums(t) for t in p]
            L = max(a for a,_ in bounds)
            U = min(z for _,z in bounds)
            # Strict overlap suffices. At L==U insist each required
            # member can have positive weight at the common part mass.
            if U and (L<U or (L==U and all(
                    sum(lo[i] for i in range(n) if t>>i&1)<U
                    or all(lo[i]>0 for i in range(n) if t>>i&1)
                    for t in p))):
                forced |= b
        return forced

    stats = Counter()
    saved = []
    first = None
    def visit(lo,hi,depth,deadline,local):
        nonlocal first
        stats["nodes"] += 1
        local[0] += 1
        tail = [i for i in range(n) if lo[i]!=hi[i]]
        ends = np.array(list(product(*[(lo[i],hi[i]) if i in tail else (lo[i],)
                                       for i in range(n)])),dtype=np.int64)
        W = ends[:,ii]*ends[:,jj]
        # Largest possible absolute W@f is < 4e15, below int64 range.
        for f in reversed(saved[-90:]):
            if np.min(W@f)>=0:
                stats["reuse"] += 1
                return True
        E = constraints(lo,hi)
        I = candidates(E)
        danger = None
        if len(I):
            V = same[I]
            poss = np.any(V,axis=0)&(e!=0)
            use = np.any(W[:,poss]>0,axis=1)
            def accept(c,B):
                assert min(c)>=0 and int(c.sum())==K
                p = c@B
                f = (1-e)*K**2+(2-6*e)*K*p-3*p*p
                if np.min(W@f)>=0:
                    saved.append(f)
                    return True
                return False
            if not np.any(use):
                assert accept(np.array([K]),V[:1])
                stats["proper"] += 1
                return True
            T = W[use].astype(float)
            T /= T.sum(axis=1)[:,None]
            # Propose a small active set of colors via costs at corners.
            # No optimality or infeasibility inference is made from it.
            if len(V)>150:
                pick = rng.choice(len(T),min(36,len(T)),replace=False)
                cost = (np.vstack([T[pick],T.mean(axis=0)])*(1+6*e))@V.T.astype(float)
                chosen = set(np.argpartition(cost,4,axis=1)[:,:5].ravel().tolist())
                chosen.update(rng.choice(len(V),32,replace=False).tolist())
                B = V[sorted(chosen)]
            else:
                B = V
            BF = B.astype(float)
            count = len(B)
            eq = np.r_[np.ones(count),0.][None,:]
            obj = np.r_[np.zeros(count),-1.]
            bounds = [(0,1)]*count+[(-8,.008)]
            q = np.full(count,1/count)
            rows,rhs = [],[]
            for step in range(18):
                p = q@BF
                f = 1-e+(2-6*e)*p-3*p*p
                raw = K*np.maximum(q,0)
                raw *= K/raw.sum()
                c = np.floor(raw).astype(np.int64)
                left = K-int(c.sum())
                if left:
                    c[np.argsort(c-raw)[:left]] += 1
                if accept(c,B):
                    stats["fitted"] += 1
                    return True
                z = T@f
                worst = np.argsort(z)[:min(5,len(z))]
                danger = ends[use][worst]
                # Supporting tangents produce LP proposals for a common
                # mixture. Only the integer, all-corners test accepts.
                gradient = T[worst]*(2-6*e-6*p)
                slopes = gradient@BF.T
                rows.extend(np.column_stack((-slopes,np.ones(len(worst)))))
                rhs.extend(z[worst]-gradient@p)
                sol = linprog(obj,A_ub=np.asarray(rows),b_ub=rhs,A_eq=eq,
                              b_eq=[1.],bounds=bounds,method="highs")
                stats["LPs"] += 1
                if not sol.success or sol.x[-1]<-1e-5:
                    break
                q = sol.x[:-1]
        else:
            stats["incompatible equilibrium supports"] += 1
        if depth>=22 or local[0]>=1800 or time.monotonic()>=deadline:
            if first is None:
                first = (lo,hi)
            return False

        def children(j):
            L,H = list(lo),list(hi)
            L[j] = H[j] = (lo[j]+hi[j])//2
            return (lo,tuple(H)),(tuple(L),hi)
        choices = [j for j in tail if hi[j]-lo[j]>=2]
        if not choices:
            if first is None:
                first = (lo,hi)
            return False
        def score(j):
            a,b = children(j)
            ca,cb = constraints(*a),constraints(*b)
            sizes = [len(candidates(x)) for x in (ca,cb)]
            released = [int((E&~x).bit_count()) for x in (ca,cb)]
            span = (hi[j]-lo[j])/D
            if danger is None:
                err = 1.
            else:
                mean = np.mean((danger[:,j]-lo[j])/(hi[j]-lo[j]))
                err = .4+2*mean*(1-mean)
            if not len(I):
                return (sum(x>0 for x in sizes),sum(released),span*err)
            return (0,0,span*err*(1+.35*min(released)+.12*sum(released)))
        j = max(choices,key=score)
        a,b = children(j)
        return visit(*a,depth+1,deadline,local) and visit(*b,depth+1,deadline,local)

    reps = [i for i in range(n) if i==min(f[i] for f in autos)]
    closed,missing = [],[]
    for k,h in enumerate(reps):
        now = time.monotonic()
        limit = now+max(0.,(start+budget-now)/(len(reps)-k))
        lo = tuple(D*int(i==h) for i in range(n))
        ok = visit(lo,(D,)*n,0,limit,[0])
        orbit = sorted({f[h] for f in autos})
        (closed if ok else missing).extend(orbit)
    print(name,"entire maximum-cell domains closed",sorted(closed),
          "remaining",sorted(missing),dict(stats),flush=True)
    if first is not None:
        w = np.add(*first)
        s = np.sqrt(w/w.sum())
        lam,Q = np.linalg.eigh(s[:,None]*A*s)
        def gram(sign):
            Z = np.rint(2000*Q*np.sqrt(np.maximum(sign*lam,0))/s[:,None]).astype(np.int64)
            return (Z@Z.T).astype(object)
        W = np.outer(w,w).astype(object)
        H = gram(1)
        L,H2 = int((W*A*H).sum()),int((W*H**2).sum())
        N = int(w.sum())
        low = Fraction(L**2,N*N*H2) if L>0 else Fraction(0)
        high = Fraction(int((W*(4000000*A+gram(-1))**2).sum()),N*N*4000000**2)
        print("  first unresolved box midpoint masses",w.tolist(),"exact s+/n²",
              str(low),str(high),flush=True)
        if low>Fraction(4,9):
            print("  CROSSING",name,"omega",max(map(len,nx.find_cliques(g))),
                  "integer Gram",H.tolist(),"L,H2",L,H2,flush=True)
    candidates.cache_clear()

for name in names:
    run(name,55)
```
