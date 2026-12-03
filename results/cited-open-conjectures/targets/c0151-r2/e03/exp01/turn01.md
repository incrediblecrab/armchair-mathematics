```python
import time
from itertools import combinations
from fractions import Fraction
from collections import Counter
import numpy as np
import networkx as nx
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix
from pysat.solvers import Solver

N, Q = 720, 1 << 17
deadline = time.monotonic() + 235
stats, seen, best, maxupper = Counter(), set(), {}, {}
cache = {}

def setup(k, r):
    pairs = list(combinations(range(k), 2))
    eid = {e:i for i,e in enumerate(pairs)}
    cuts = np.array([[eid[e] for e in combinations(c, 2)]
                     for c in combinations(range(k), r+1)], dtype=np.int32)
    return pairs, np.array(pairs).T, cuts

def greedy(k, r, pairs, order):
    adj = [0]*k
    def has_clique(mask, h):
        if h == 1:
            return bool(mask)
        while mask.bit_count() >= h:
            bit = mask & -mask
            mask ^= bit
            if has_clique(mask & adj[bit.bit_length()-1], h-1):
                return True
        return False
    A = np.zeros((k,k), dtype=np.int64)
    for e in order:
        i,j = pairs[e]
        if not has_clique(adj[i] & adj[j], r-1):
            adj[i] |= 1 << j
            adj[j] |= 1 << i
            A[i,j] = A[j,i] = 1
    return A

def grams(A, w):
    d = np.sqrt(w / w.sum())
    z,V = np.linalg.eigh(A * np.outer(d,d))
    def factor(sign):
        u = sign*z > 0
        return np.rint(Q * V[:,u] * np.sqrt(sign*z[u]) / d[:,None]).astype(np.int64)
    L,B = factor(1),factor(-1)
    return L, L@L.T, B@B.T

def record(A, w, budget, rngkey):
    k = len(w)
    pairs, (i,j), _ = cache[k,budget]
    mask = sum(int(a) << b for b,a in enumerate(A[i,j]))
    key = (k,budget,mask,tuple(map(int,w)))
    if key in seen:
        return
    seen.add(key)
    G = nx.from_numpy_array(A)
    clique = max(nx.find_cliques(G), key=len)
    r = len(clique)
    assert 2 <= r <= budget
    with Solver(name="g3") as sat:
        for a in range(k):
            sat.add_clause([1+a*r+c for c in range(r)])
        for a,b in G.edges:
            for c in range(r):
                sat.add_clause([-(1+a*r+c), -(1+b*r+c)])
        for c,a in enumerate(clique):
            sat.add_clause([1+a*r+c])
        colorable = sat.solve()
    L,T,U = grams(A,w)
    T,U = T.astype(object),U.astype(object)
    W = np.outer(w,w).astype(object)
    den = int(w.sum())**2 * Q**4 * (r-1)**2
    lo = Fraction(r*r*int(np.sum(W*T*(2*Q**2*A-T))), den)
    hi = Fraction(r*r*int(np.sum(W*(Q**2*A+U)**2)), den)
    # For an r-coloring, Y_ab = 1[same color]-1/r is PSD and |A_ab+Y_ab| <= 1-1/r.
    if colorable:
        hi = min(hi, Fraction(1))
    classes = Counter()
    for row,weight in zip(A,w):
        classes[tuple(row)] += int(weight)
    if len(classes) == r and len(set(classes.values())) == 1:
        lo = hi = Fraction(1)
    assert lo <= hi
    group = (budget,k)
    stats[group,"objects"] += 1
    stats[group,"equality"] += lo == hi == 1
    stats[group,"unresolved"] += lo <= 1 < hi
    if not colorable:
        stats[group,"noncolorable"] += 1
        maxupper[group] = max(maxupper.get(group,Fraction(0)),hi)
        if group not in best or lo > best[group][0]:
            best[group] = lo,hi,r,hex(mask),list(map(int,w)),rngkey
    if lo > 1:
        print("EXACT CROSSING: k,omega,edge_mask,w,Q,L,normalized_lower",
              k,r,hex(mask),w.tolist(),Q,L.tolist(),lo,flush=True)
        raise SystemExit
    if lo <= 1 < hi:
        print("NEEDS ROOT ISOLATION",r,hex(mask),w.tolist(),lo,hi,flush=True)

def edge_step(A,w,T,r,data,known,rng):
    k = len(w)
    pairs,(i,j),cuts = data
    m = len(pairs)
    c = w[i]*w[j]*T[i,j]
    eligible = c > 0
    inc = A.copy()
    inc[i[~eligible],j[~eligible]] = inc[j[~eligible],i[~eligible]] = 0
    val = int(c @ inc[i,j])
    def try_order(order):
        nonlocal inc,val
        H = greedy(k,r,pairs,[e for e in order if eligible[e]])
        v = int(c @ H[i,j])
        if v > val:
            inc,val = H,v
    try_order(np.argsort(-c))
    try_order(np.argsort(-c*rng.uniform(.65,1.35,m)))
    a,b = divmod(k,r)
    t = (k*k - (r-b)*a*a - b*(a+1)**2)//2
    x = np.zeros(m,dtype=bool)
    top = np.argsort(-c)[:t]
    x[top] = eligible[top]
    if int(c @ x) == val:
        stats[(r,k),"integer_bound_optimal"] += 1
        return inc
    end = min(deadline,time.monotonic()+1.4)
    while True:
        bad = np.flatnonzero(x[cuts].all(axis=1))
        if not len(bad) and int(c @ x) > val:
            inc = np.zeros_like(A)
            inc[i,j] = inc[j,i] = x
            val = int(c @ x)
        known.update(map(int,bad))
        remaining = end-time.monotonic()
        if remaining < .07:
            break
        ids = cuts[np.fromiter(known,dtype=np.intp)]
        h = cuts.shape[1]
        rows = np.repeat(np.arange(len(ids)),h)
        C = csr_matrix((np.ones(ids.size),(rows,ids.ravel())),shape=(len(ids),m))
        cons = [LinearConstraint(np.ones((1,m)), -np.inf,t)]
        if len(ids):
            cons.append(LinearConstraint(C,-np.inf,h-1))
        res = milp(-c.astype(float)/max(1,int(c.max())), integrality=np.ones(m),
                   bounds=Bounds(np.zeros(m),eligible.astype(float)), constraints=cons,
                   options={"time_limit":remaining,"mip_rel_gap":0.0,"presolve":k<=14})
        if res.x is None:
            break
        x = res.x > .5
        if not x[cuts].all(axis=1).any():
            H = np.zeros_like(A)
            H[i,j] = H[j,i] = x
            if int(c @ x) > val:
                inc,val = H,int(c @ x)
            if res.status == 0:
                stats[(r,k),"milp_optimal"] += 1
                return inc
            break
        try_order(np.lexsort((-c,~x)))
    stats[(r,k),"limited_edge_steps"] += 1
    return inc

def mass_step(A,w,T,floor,rng):
    T = T.astype(object)
    H = T*(2*Q**2*A-T)
    g = H @ w
    w = w.copy()
    pairs = list(combinations(range(len(w)),2))
    for _ in range(12):
        changed = False
        for e in rng.permutation(len(pairs)):
            i,j = pairs[e]
            left,right = int(floor-w[i]),int(w[j]-floor)
            b = int(g[i]-g[j])
            a = int(H[i,i]+H[j,j]-2*H[i,j])
            ts = [0,left,right]
            if a < 0:
                t = b//(-a)
                ts.extend(max(left,min(right,u)) for u in (t,t+1))
            t = max(ts,key=lambda u:u*(2*b+a*u))
            if t:
                w[i] += t
                w[j] -= t
                g += t*(H[:,i]-H[:,j])
                changed = True
        if not changed:
            break
    assert w.sum() == N and w.min() >= floor
    return w

for rep in range(4):
    for k in (10,12,16,20,24):
        for r in (3,4):
            if time.monotonic() >= deadline:
                break
            seed = 261021388 + 10000*rep + 10*k + r
            rng = np.random.default_rng(seed)
            if (k,r) not in cache:
                cache[k,r] = setup(k,r)
            data = cache[k,r]
            pairs,_,_ = data
            A = greedy(k,r,pairs,rng.permutation(len(pairs)))
            if rep % 2:
                drop = np.triu(rng.random((k,k)) < .12,1)
                A *= ~(drop | drop.T)
            f = N//(2*k)
            w = f + rng.multinomial(N-k*f,rng.dirichlet(np.full(k,1.5)))
            known = set()
            stats[(r,k),"starts"] += 1
            record(A,w,r,seed)
            for floor in (f,max(1,f//3),1,1):
                if time.monotonic() >= deadline:
                    break
                _,T,_ = grams(A,w)
                A = edge_step(A,w,T,r,data,known,rng)
                record(A,w,r,seed)
                w = mass_step(A,w,T,floor,rng)
                record(A,w,r,seed)
        if time.monotonic() >= deadline:
            break
    if time.monotonic() >= deadline:
        break

print("R = s+ / [n^2 (1-1/actual_omega)^2]; mask bit e indexes lexicographic unordered pairs from 0.")
for group in sorted({g for g,_ in stats}):
    print(group,{s:v for (g,s),v in stats.items() if g==group})
    if group in best:
        lo,hi,r,mask,w,seed = best[group]
        upper = maxupper[group]
        print(" noncolorable max R enclosure, units 1e-9:",
              (lo*10**9).__floor__(),(upper*10**9).__ceil__())
        print(" best lower witness: omega,mask,w,seed,exact R enclosure:",
              r,mask,w,seed,str(lo),str(hi))
```
