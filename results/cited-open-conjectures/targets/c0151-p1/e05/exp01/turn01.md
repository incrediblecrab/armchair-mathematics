```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from itertools import combinations
from collections import Counter
import numpy as np
import sympy as sp
from scipy.optimize import linprog, minimize
from scipy.sparse import csr_matrix

rng = np.random.default_rng(413307)
deadline = time.monotonic() + 225
stats = Counter()
best = {}
seen = set()

def edges(A):
    return [(i, j) for i, j in combinations(range(len(A)), 2) if A[i, j]]

def clique_check(A):
    E = set(edges(A))
    k = len(A)
    assert all(not all(e in E for e in combinations(S, 2))
               for S in combinations(range(k), 4))
    return next((S for S in combinations(range(k), 3)
                 if all(e in E for e in combinations(S, 2))), None)

def color3(A):
    nbr = [set(np.flatnonzero(row)) for row in A]
    c = [-1] * len(A)
    def visit():
        todo = [i for i, x in enumerate(c) if x < 0]
        if not todo:
            return True
        used = {i: {c[j] for j in nbr[i] if c[j] >= 0} for i in todo}
        i = max(todo, key=lambda j: (len(used[j]), len(nbr[j])))
        for v in range(min(2, max(c) + 1) + 1):
            if v not in used[i]:
                c[i] = v
                if visit():
                    return True
                c[i] = -1
        return False
    return visit()

def seed(k, kind):
    A = np.zeros((k, k), dtype=int)
    if kind == 0:  # Two diamonds with one common tip; opposite tips adjacent.
        E = [(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(0,5),(4,5),(4,6),(5,6),(3,6)]
    elif kind == 1:  # Odd wheel.
        E = [(i, (i+1) % 5) for i in range(5)] + [(5, i) for i in range(5)]
    else:
        E = [(i,j) for i,j in combinations(range(7), 2) if j-i not in (1,6)]
    for i, j in E:
        A[i,j] = A[j,i] = 1
    for i, j in rng.permutation(list(combinations(range(k), 2))):
        S = np.flatnonzero(A[i] & A[j])
        if not A[i,j] and not A[np.ix_(S,S)].any():
            A[i,j] = A[j,i] = 1
    assert clique_check(A) and not color3(A)
    return A

def factor(A, w):
    d = np.sqrt(w)
    lam, U = np.linalg.eigh(d[:,None] * A * d)
    pos = lam > 1e-11
    return U[:,pos] * np.sqrt(lam[pos]) / d[:,None]

def certificate(A, w, V):
    W = np.array(w, dtype=object)
    K = np.asarray(V, dtype=object) @ np.asarray(V, dtype=object).T
    L = int(W @ (A*K) @ W)
    H = int(W @ (K*K) @ W)
    return L, H, 9*L*L - 4*int(sum(w))**2*H

def inspect(A, w, stage):
    key = (A.tobytes(), tuple(w))
    if key in seen:
        return
    seen.add(key)
    tri = clique_check(A)
    if not tri:
        stats["triangle-free"] += 1
        return
    three = color3(A)
    n = int(sum(w))
    p = sp.Matrix((A*w).tolist()).charpoly().as_poly()
    lo = hi = sp.S.Zero
    for (a,b), mult in p.intervals(eps=sp.Rational(1,10**8)):
        lo += mult * max(a,0)**2
        hi += mult * max(b,0)**2
    lo, hi = 9*lo/(4*n*n), 9*hi/(4*n*n)
    label = "3-colorable" if three else "non-3-colorable"
    verdict = "strict below" if hi < 1 else "equality" if lo == hi == 1 else "above" if lo > 1 else "unresolved"
    stats[(label, verdict)] += 1
    if label not in best or lo > best[label][0]:
        best[label] = (lo, hi, A.copy(), w.copy(), tri, stage)
    if lo > 1:
        F = factor(A,w)
        for scale in (10**2,10**4,10**6,10**8,10**10):
            V = np.rint(scale*F).astype(np.int64)
            L,H,gap = certificate(A,w,V)
            if L > 0 and gap > 0:
                print("CROSSING: edges, w, triangle, integer vector rows, L,H,n,gap:",
                      edges(A), w.tolist(), tri, V.tolist(), L,H,n,gap, flush=True)
                raise SystemExit
        print("Exact root crossing; rational witness needs more precision:",
              edges(A), w.tolist(), tri, lo, hi, flush=True)
        raise SystemExit

def optimize_weights(A, w):
    n, k = int(sum(w)), len(w)
    def objective(x):
        d = np.sqrt(x)
        l,U = np.linalg.eigh(d[:,None]*A*d)
        t = np.maximum(l,0)**2
        return -t.sum()/n**2, -2*((U*U)@t)/(x*n**2)
    res = minimize(objective, w.astype(float), jac=True, method="SLSQP",
                   bounds=[(1,n-k+1)]*k,
                   constraints=[dict(type="eq",fun=lambda x:x.sum()-n,
                                     jac=lambda x:np.ones(k))],
                   options=dict(ftol=1e-12,maxiter=100))
    if not res.success:
        stats["weight optimizer: "+res.message] += 1
        return w.copy()
    x = np.maximum(res.x,1)
    z = np.floor(x).astype(int)
    rem = n-int(z.sum())
    assert 0 <= rem <= k
    z[np.argsort(-(x-z))[:rem]] += 1
    return z if objective(z)[0] <= objective(w)[0] else w.copy()

def edge_oracle(A,w,V,seconds):
    # Exact branch-and-bound. Floating LP output supplies only candidate
    # nonnegative dual multipliers; every pruning bound is recomputed in Z.
    k = len(w)
    I,J = np.triu_indices(k,1)
    m = len(I)
    K = V@V.T
    c = (w[I]*w[J]*K[I,J]).astype(np.int64)
    subs = np.arange(1<<k)
    masks = ((subs[:,None] >> np.arange(k)) & 1)
    masks = masks[masks.sum(axis=1)>=4]
    sizes = masks.sum(axis=1)
    M = masks[:,I]*masks[:,J]
    rhs = sizes*sizes//3
    # Redundant valid Turan cuts using replicated cells.
    levels = np.unique(w)
    Z = np.array([w] + [np.minimum(w,t) for t in levels] +
                 [np.maximum(w-t,0) for t in levels[:-1]])
    M = np.vstack([M,Z[:,I]*Z[:,J]])
    rhs = np.r_[rhs,Z.sum(axis=1)**2//3]
    D = csr_matrix(M)
    b0 = np.zeros(m,dtype=int)
    b1 = (c>0).astype(int)
    inc = A[I,J]*b1
    val = int(c@inc)
    for h in range(24):
        col = rng.integers(3,size=k)
        for _ in range(5):
            for i in rng.permutation(k):
                costs = np.bincount(col,weights=w*np.maximum(K[i],0),minlength=3)
                costs[col[i]] -= w[i]*max(0,K[i,i])
                col[i] = np.argmin(costs)
        x = (col[I]!=col[J])*b1
        if c@x > val:
            inc,val = x.copy(),int(c@x)
    limit = min(deadline,time.monotonic()+seconds)
    stack = [(b0,b1)]
    nodes = 0
    while stack and time.monotonic() < limit:
        l,u = stack.pop()
        nodes += 1
        if np.any(D@l > rhs):
            continue
        if int(c@u) <= val:
            continue
        lp = linprog(-c, A_ub=D, b_ub=rhs, bounds=np.column_stack([l,u]),
                     method="highs-ds")
        if not lp.success:
            raise RuntimeError(lp.message)
        x = np.floor(lp.x+0.5).astype(int)
        if c@x > val and np.all(D@x <= rhs):
            assert np.all(l <= x) and np.all(x <= u)
            inc,val = x.copy(),int(c@x)
        den = 1<<20
        y = np.rint(den*np.maximum(-lp.ineqlin.marginals,0)).astype(np.int64)
        nz = np.flatnonzero(y)
        yy = y[nz].astype(object)
        red = c.astype(object)*den - yy@M[nz]
        bound = int(yy@rhs[nz] + np.maximum(red,0)@u + np.minimum(red,0)@l)//den
        if bound <= val:
            continue
        free = np.flatnonzero(l<u)
        if not len(free):
            continue
        j = free[np.argmax(np.minimum(lp.x[free],1-lp.x[free]))]
        u0,l1 = u.copy(),l.copy()
        u0[j],l1[j] = 0,1
        children = [(l,u0),(l1,u)]
        stack.extend(children if lp.x[j]>=0.5 else reversed(children))
    out = np.zeros_like(A)
    out[I,J] = out[J,I] = inc
    assert clique_check(out) or not any(all(out[e] for e in combinations(S,2))
                                         for S in combinations(range(k),3))
    return out, not stack, nodes

for trial in range(42):
    if time.monotonic() >= deadline:
        break
    k = (10,11,12)[(trial//3)%3]
    A = seed(k,trial%3)
    w = rng.integers(2,9,size=k)
    inspect(A,w,"seed")
    for step in range(4):
        if time.monotonic() >= deadline:
            break
        F = factor(A,w)
        sigma = (0 if step==0 and trial%2==0 else
                 (0.32 if color3(A) else (0.10,0.22,0.40)[trial%3]))
        V = np.rint(128*(F+sigma*rng.normal(size=F.shape))).astype(np.int64)
        B,done,nodes = edge_oracle(A,w,V,4.0)
        stats["proved edge optima" if done else "time-limited incumbents"] += 1
        stats["exact branch nodes"] += nodes
        add = np.count_nonzero(np.triu(B>A,1))
        delete = np.count_nonzero(np.triu(A>B,1))
        if add and delete:
            stats["updates both adding and deleting"] += 1
        L,H,gap = certificate(B,w,V)
        if L>0 and gap>0:
            print("CROSSING",edges(B),w.tolist(),clique_check(B),V.tolist(),
                  L,H,int(sum(w)),gap,flush=True)
            raise SystemExit
        inspect(B,w,"edge update")
        w = optimize_weights(B,w)
        inspect(B,w,"weight update")
        A = B
    stats["seeds started"] += 1

print("counts:",dict(stats))
for label,(lo,hi,A,w,tri,stage) in best.items():
    print(label,stage,"floor/ceil(10^9 R):",sp.floor(10**9*lo),sp.ceiling(10**9*hi))
    print("w:",w.tolist(),"edges:",edges(A),"triangle:",tri)
    V = np.rint(1024*factor(A,w)).astype(np.int64)
    print("n and exact L,H,9L^2-4n^2H for rounded witness:",int(sum(w)),certificate(A,w,V))
```
