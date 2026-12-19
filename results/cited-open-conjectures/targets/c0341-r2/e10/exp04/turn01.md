```python
from itertools import product
from collections import Counter
from fractions import Fraction
from math import lcm, gcd
from functools import reduce
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Branch vertices: u_i=i, v_i=5+i, N=10, S=11.
E = [[(10,i) for i in range(5)],
     [(11,5+i) for i in range(5)],
     [(i,(i+1)%5) for i in range(5)],
     [(5+i,5+(i+1)%5) for i in range(5)],
     [(i,5+i) for i in range(5)],
     [(i,5+(i-1)%5) for i in range(5)]]
adj = [[] for _ in range(12)]
for t, edges in enumerate(E):
    for a,b in edges:
        adj[a].append((b,t))
        adj[b].append((a,t))

# A cycle with at least six core edges cannot have odd length below seven.
profiles, cycle_counts = set(), Counter()
def dfs(path, types):
    for b,t in adj[path[-1]]:
        if b == path[0]:
            if len(path) >= 3 and path[1] < path[-1]:
                cycle_counts[len(path)] += 1
                tt = types + (t,)
                profiles.add(tuple(tt.count(j) for j in range(6)))
        elif len(path) < 5 and b > path[0] and b not in path:
            dfs(path+(b,), types+(t,))
for a in range(12):
    dfs((a,), ())
L = np.array(list(product(range(1,6), repeat=6)), dtype=int)
sums = L @ np.array(sorted(profiles)).T
valid = set(map(tuple, L[~np.any((sums == 3) | (sums == 5), axis=1)].tolist()))
def minimal(x):
    return not any(x[:i]+(v-2,)+x[i+1:] in valid
                   for i,v in enumerate(x) if v >= 3)
mins = sorted(x for x in valid if minimal(x))
def canon(x):
    a,b,c,d,e,f = x
    return min((a,b,c,d,e,f),(b,a,d,c,e,f),
               (a,b,c,d,f,e),(b,a,d,c,f,e))
cases = sorted(set(map(canon,mins)))
print("core cycles by size:", sorted(cycle_counts.items()), "profiles:", len(profiles))
print("vectors, admissible, parity-minimal, minimal up to isomorphisms:",
      len(L), len(valid), len(mins), len(cases), flush=True)

rot5 = lambda m: ((m << 1) & 31) | (m >> 4)
def rotate(m):
    return (m & 3072) | rot5(m & 31) | (rot5((m >> 5) & 31) << 5)
reps = []
for m in range(4096):
    orb = [m]
    for _ in range(4):
        orb.append(rotate(orb[-1]))
    if m == min(orb):
        reps.append(m)
assert len(reps) == 832
B = np.array([[(m>>10)&1, (m>>11)&1, (m&31).bit_count(),
               ((m>>5)&31).bit_count()] for m in reps], dtype=int)
T = np.zeros((832,6,4), dtype=int)
for r,m in enumerate(reps):
    for t,edges in enumerate(E):
        for a,b in edges:
            T[r,t,2*((m>>a)&1)+((m>>b)&1)] += 1

def rationalize(v):
    f = [Fraction(float(i)).limit_denominator(1000000) for i in v]
    d = lcm(*(x.denominator for x in f))
    return np.array([int(x*d) for x in f], dtype=object), d

def pathmax(w, a, b):
    skip, take = (None,0) if a else (0,None)
    for x in w:
        skip, take = (max(v for v in (skip,take) if v is not None),
                      None if skip is None else skip+x)
    return skip if b else max(v for v in (skip,take) if v is not None)

def solve(x):
    start, nw = [], 4
    for ell in x:
        start.append(nw)
        nw += ell-1
    long = [t for t in range(6) if x[t]>1]
    n = nw + 4*len(long)
    ok = np.ones(832,dtype=bool)
    for t in range(6):
        if x[t]==1:
            ok &= (T[:,t,3]==0)
    nr = int(ok.sum())
    top = np.zeros((nr,n),dtype=int)
    top[:,:4] = B[ok]
    extra = []
    for h,t in enumerate(long):
        j, m = nw+4*h, x[t]-1
        top[:,j:j+4] = T[ok,t,:]
        for s in range(4):
            for p in range(1,1<<m):
                if p & (p<<1) or ((s>>1) and p&1) or ((s&1) and (p>>(m-1))):
                    continue
                row = np.zeros(n,dtype=int)
                row[start[t]:start[t]+m] = [(p>>i)&1 for i in range(m)]
                row[j+s] = -1
                extra.append(row)
    A = np.vstack([top]+extra)
    rhs = np.r_[np.ones(nr,dtype=int),np.zeros(len(extra),dtype=int)]
    c = np.array([1,1,5,5]+[5]*(nw-4)+[0]*(n-nw),dtype=int)
    res = linprog(-c,A_ub=csr_matrix(A),b_ub=rhs,bounds=(0,None),method="highs-ds")
    assert res.success, (x,res.message)

    # Exact upper certificate: nonnegative row multipliers with A^T y >= c.
    y, dy = rationalize(-res.ineqlin.marginals)
    nz = np.flatnonzero(y)
    assert min(y)>=0 and np.all(y[nz] @ A[nz] >= c.astype(object)*dy), ("upper",x)
    upper = Fraction(int(y[nz] @ rhs[nz]),dy)

    # Exact lower certificate: independent recomputation of M by endpoint DP.
    w, _ = rationalize(res.x[:nw])
    g = reduce(gcd,map(int,w))
    w = w//g
    assert min(w)>=0
    score = B[ok] @ w[:4]
    for t in long:
        ww = w[start[t]:start[t]+x[t]-1]
        z = np.array([pathmax(ww,s>>1,s&1) for s in range(4)],dtype=object)
        score += T[ok,t,:] @ z
    W, M = int(c[:nw] @ w), int(max(score))
    assert Fraction(W,M)==upper, ("gap",x,W,M,upper)
    return upper, (x,tuple(map(int,w)),W,M)

hist = Counter()
best, winners = Fraction(0), []
for x in cases:
    value, cert = solve(x)
    hist[value] += 1
    if value > best:
        best, winners = value, []
    if value == best:
        winners.append(cert)
print("exact optima on minimal representatives:",
      [(str(v),hist[v]) for v in sorted(hist)])
print("family maximum:",best,"maximizing minimal representatives:",len(winners))
print("first maximizer (lengths; weights N,S,U,V then interiors in path order; W; M):",
      winners[0])
```
