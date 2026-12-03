```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools as it
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(8149723)
D = 8192
core = np.array([[int((i-j) % 7 not in (0, 1, 6)) for j in range(7)]
                 for i in range(7)], dtype=np.int64)
coretri = [q for q in it.combinations(range(7), 3)
           if all(core[i,j] for i,j in it.combinations(q, 2))]

def allocate(x, n, floor=1):
    y = np.maximum(0, np.asarray(x)*n-floor)
    y = y*((n-len(x)*floor)/y.sum()) if y.sum() else np.full(len(x), n/len(x)-floor)
    a = np.floor(y).astype(np.int64) + floor
    a[np.argsort(-(y-np.floor(y)))[:n-int(a.sum())]] += 1
    assert a.sum() == n and a.min() >= floor
    return a

def improve(A, w, floor):
    n, t = int(w.sum()), len(w)
    def f(x):
        v = np.sqrt(x)
        l, U = np.linalg.eigh(v[:,None]*A*v)
        h = np.maximum(l, 0)**2
        return -h.sum(), -2*((U*U) @ h)/x
    x = allocate(w/n, n, floor)/n
    res = minimize(f, x, jac=True, method="SLSQP",
                   bounds=[(floor/n, 1)]*t,
                   constraints=[dict(type="eq",fun=lambda u:u.sum()-1,
                                     jac=lambda u:np.ones(t))],
                   options=dict(ftol=1e-12,maxiter=100))
    a = allocate(res.x, n, floor)
    return a if min(w)<floor or f(a/n)[0] < f(w/n)[0] else w

def assess(A, w):
    n = int(w.sum())
    v = np.sqrt(w)
    l, U = np.linalg.eigh(v[:,None]*A*v)
    def factor(sign):
        return np.rint(D*U*np.sqrt(np.maximum(sign*l,0))/v[:,None]).astype(np.int64)
    Z, Y = factor(1), factor(-1)
    W = w.astype(object)
    AW = A*W[:,None]*W
    def lq(V):
        V = V.astype(object)
        H = V.T @ (W[:,None]*V)
        return int((AW*(V @ V.T)).sum()), int((H*H).sum())
    L,Q = lq(Z)
    b,c = lq(Y)
    lo = Fraction(9*max(L,0)**2,4*n*n*Q) if Q else Fraction(0)
    hi = Fraction(9*(int(AW.sum())*D**4 + 2*b*D**2+c),4*n*n*D**4)
    assert lo <= hi
    if L>0 and 9*L*L>4*n*n*Q:
        assert np.array_equal(A[:7,:7],core)
        assert all(sum(A[i,j] for i,j in it.combinations(q,2))<=5
                   for q in it.combinations(range(len(w)),4))
        print("HIT: edges, integer weights, integer Gram rows, L,Q,n",
              [(i,j) for i,j in it.combinations(range(len(w)),2) if A[i,j]],
              w.tolist(), Z.tolist(), L,Q,n, flush=True)
        raise SystemExit
    assert len(w)*int(abs(Z).max())**2*n*n < 2**62
    return (Z @ Z.T)*w[:,None]*w, lo, hi

def optimize_edges(A, C, free, forbidden, maskrange, nodecap):
    # First obtain an incumbent by optimizing entire stars, including deletions.
    B = A.copy()
    t = len(A)
    for a in rng.permutation(np.arange(7,t)):
        vs = [i for i in range(t) if i!=a]
        allowed = maskrange
        for i,j,k in it.combinations(range(t-1),3):
            if B[vs[i],vs[j]] and B[vs[i],vs[k]] and B[vs[j],vs[k]]:
                f = (1<<i)|(1<<j)|(1<<k)
                allowed = allowed[(allowed & f)!=f]
        scores = np.zeros(1 << (t-1),dtype=np.int64)
        for h,i in enumerate(vs):
            p = 1<<h
            scores[p:2*p] = scores[:p]+C[a,i]
        best = int(allowed[np.argmax(scores[allowed])])
        if scores[best] > C[a] @ B[a]:
            for h,i in enumerate(vs):
                B[a,i] = B[i,a] = (best>>h)&1

    # Full edge optimization is minimum-weight hitting set on the forbidden
    # fours. Nonpositive free edges can all be absent for this fixed witness.
    cost = [int(C[i,j]) for i,j in free]
    positive = sum(1<<e for e,c in enumerate(cost) if c>0)
    Fs = [q for q in forbidden if all(cost[e]>0 for e in q)]
    Fs.sort(key=lambda q:-min(cost[e] for e in q))
    hits = [0]*len(free)
    for h,q in enumerate(Fs):
        for e in q:
            hits[e] |= 1<<h
    overlap = []
    mincost = []
    for q in Fs:
        u = 0
        for e in q:
            u |= hits[e]
        overlap.append(u)
        mincost.append(min(cost[e] for e in q))
    bestmask = sum(1<<e for e,(i,j) in enumerate(free) if cost[e]>0 and not B[i,j])
    bestcost = sum(c for e,c in enumerate(cost) if bestmask>>e&1)
    allrows = (1<<len(Fs))-1
    nodes = 0
    truncated = False
    seen = {}
    def dfs(rows, spent, deleted):
        nonlocal nodes,truncated,bestmask,bestcost
        if spent>=bestcost:
            return
        if not rows:
            bestcost,bestmask = spent,deleted
            return
        if nodes>=nodecap:
            truncated = True
            return
        if spent>=seen.get(rows,bestcost):
            return
        seen[rows] = spent
        nodes += 1
        # A packing of constraints with disjoint edge sets gives an integer bound.
        r, bound = rows, spent
        while r:
            h = (r & -r).bit_length()-1
            bound += mincost[h]
            if bound>=bestcost:
                return
            r &= ~overlap[h]
        h = (rows & -rows).bit_length()-1
        for e in sorted(Fs[h],key=lambda e:cost[e]/(rows & hits[e]).bit_count()):
            dfs(rows & ~hits[e],spent+cost[e],deleted|(1<<e))
    dfs(allrows,0,0)
    present = positive & ~bestmask
    for e,(i,j) in enumerate(free):
        B[i,j] = B[j,i] = (present>>e)&1
    assert all(not all(B[free[e]] for e in q) for q in forbidden)
    assert (B*C).sum() >= (A*C).sum()
    return B, not truncated

for t in range(11,17):
    free = [(i,j) for i,j in it.combinations(range(t),2) if j>=7]
    index = {e:i for i,e in enumerate(free)}
    forbidden = []
    for quad in it.combinations(range(t),4):
        p = list(it.combinations(quad,2))
        if all(j>=7 or core[i,j] for i,j in p):
            forbidden.append(tuple(index[i,j] for i,j in p if j>=7))
    maskrange = np.arange(1<<(t-1),dtype=np.int32)
    for mult in (4,120):
        n = mult*t
        seen = {}
        lo = hi = Fraction(0)
        solved = calls = added = deleted = 0
        for rep in range(10):
            A = np.zeros((t,t),dtype=np.int64)
            A[:7,:7] = core
            for e in rng.permutation(len(free)):
                i,j = free[e]
                s = np.flatnonzero(A[i] & A[j])
                if rng.random() < (0.50,0.78,1.0)[rep%3] and not A[np.ix_(s,s)].any():
                    A[i,j] = A[j,i] = 1
            p = rng.gamma((0.6,2.,5.)[rep%3],1,t)
            if rep%4==1:
                p[7:] *= 15
            if rep%4==2:
                p[list(coretri[rep%len(coretri)])] *= 15
            w = allocate(p/p.sum(),n)
            for step in range(6):
                key = (A.tobytes(),w.tobytes())
                if key not in seen:
                    seen[key] = assess(A,w)
                C,lb,ub = seen[key]
                lo,hi = max(lo,lb),max(hi,ub)
                if step==5:
                    break
                B,done = optimize_edges(A,C,free,forbidden,maskrange,2400)
                calls += 1
                solved += done
                added += int((B>A).sum())//2
                deleted += int((B<A).sum())//2
                # Some starts stay in the interior for the first two updates.
                floor = max(1,mult//4) if rep%2 and step<2 else 1
                v = improve(B,w,floor)
                if np.array_equal(A,B) and np.array_equal(w,v) and floor==1:
                    break
                A,w = B,v
        scale = 10**8
        print("t,n,unique,globally_optimal_edge_calls/all,added,deleted,"
              "certified_max_9s+/(4n^2)_in_units_1e-8:",
              t,n,len(seen),f"{solved}/{calls}",added,deleted,
              int(lo*scale),-((-hi*scale)//1),flush=True)
```
