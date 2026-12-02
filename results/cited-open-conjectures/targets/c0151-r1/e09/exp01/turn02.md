```python
import time
from collections import Counter
from fractions import Fraction as F
from itertools import combinations

import networkx as nx
import numpy as np
from pysat.solvers import Solver

rng = np.random.default_rng(126739)
clock = time.monotonic
start = clock()
stats = Counter()
best = {}
seen = set()
cap = F(9, 16)

def graph6(B):
    return nx.to_graph6_bytes(nx.from_numpy_array(B), header=False).decode().strip()

def cliques(B, k):
    return [s for q in nx.find_cliques(nx.from_numpy_array(B))
            for s in combinations(sorted(q), k)]

def masks(B):
    return [sum(1 << int(j) for j in np.flatnonzero(row)) for row in B]

def split(B, k, l):
    # Positive literals: membership in the second part.
    clauses = [[v+1 for v in q] for q in set(cliques(B, k+1))]
    clauses += [[-v-1 for v in q] for q in set(cliques(B, l+1))]
    with Solver(name="g3", bootstrap_with=clauses) as s:
        return s.solve()

def seed(h, trial):
    # On 11 or 12 vertices, mutate a (3,5)-Ramsey graph by single flips.
    # Neither a (1,3) nor a (2,2) clique-budget partition is possible:
    # R(3,4)=9 and R(3,3)=6. Also check both properties directly by SAT.
    k = 11 + (trial % 2) if h > 11 else 11
    S = rng.permutation(13)[:k]
    H = np.array([[(int(i)-int(j)) % 13 in (1,5,8,12) for j in S] for i in S], dtype=np.int8)
    base = 1 - np.eye(k, dtype=np.int8) - H
    for _ in range(240):
        i, j = sorted(map(int, rng.choice(k, 2, replace=False)))
        if base[i,j]:
            if np.any(H[i] & H[j]):
                continue
        else:
            c = np.flatnonzero(base[i] & base[j])
            if any(base[a,b] and base[b,d] and base[a,d] for a,b,d in combinations(c,3)):
                continue
        base[i,j] = base[j,i] = 1-base[i,j]
        H[i,j] = H[j,i] = 1-base[i,j]
    assert not split(base, 1, 3) and not split(base, 2, 2)
    B = np.zeros((h,h), dtype=np.int8)
    B[:k,:k] = base
    edges = [(i,j) for i,j in combinations(range(h),2) if j>=k]
    for e in rng.permutation(len(edges)):
        i,j = edges[e]
        c = np.flatnonzero(B[i] & B[j])
        if not any(B[a,b] and B[b,d] and B[a,d] for a,b,d in combinations(c,3)):
            B[i,j] = B[j,i] = 1
    assert max(map(len,nx.find_cliques(nx.from_numpy_array(B)))) == 4
    return B, k

def gram(V, a, sign, d=10**8):
    R = np.rint(d * V * np.sqrt(np.maximum(sign*a, 0))).astype(np.int64).astype(object)
    return R, R @ R.T

def audit(B, t):
    ix = np.flatnonzero(t)
    B = B[np.ix_(ix, ix)]
    t = t[ix]
    key = B.tobytes(), tuple(map(int,t))
    if key in seen:
        return
    seen.add(key)
    g = nx.from_numpy_array(B)
    clique = max(nx.find_cliques(g), key=len)
    k = len(clique)
    assert k <= 4
    n = sum(int(a)**2 for a in t)
    w = t.astype(object)**2
    L = t.astype(object)[:,None]*B*t
    a, V = np.linalg.eigh(L.astype(float)/n)
    R, Q = gram(V,a,1)
    dot = int((L*Q).sum())
    norm = int((Q*Q).sum())
    lo = F(max(0,dot)**2,n*n*norm) if norm else F(0)
    _, N = gram(V,a,-1)
    T = 10**16*L+n*N
    hi = F(int((T*T).sum()), n*n*10**32)
    assert lo <= hi
    truecap = F((k-1)**2,k*k)
    if lo > truecap:
        print("EXACT COUNTEREXAMPLE", graph6(B), list(g.edges), t.tolist(), n, clique,
              "R", R.tolist(), "dot", dot, "norm", norm,
              "margin", k*k*dot**2-(k-1)**2*n*n*norm, flush=True)
        raise SystemExit
    groups = {}
    for i, row in enumerate(B):
        groups[row.tobytes()] = groups.get(row.tobytes(),0) + w[i]
    if len(groups) == k and len(set(groups.values())) == 1:
        lo = hi = truecap
        stats["balanced"] += 1
    stats["audits"] += 1
    stats["exact_pass"] += (hi <= truecap)
    if k != 4:
        return
    D = F(3,4) - F(int(w @ B.astype(object) @ w),n*n)
    if not F(1,1764) < D < F(3,16):
        return
    stats["in_window"] += 1
    if not nx.is_connected(nx.complement(g)) or split(B,1,3) or split(B,2,2):
        return
    stats["irreducible_window"] += 1
    labels = ["irreducible"]
    if min(w)*8*len(t) >= n:
        labels += ["irreducible, min mass >= 1/(8h)"]
    for label in labels:
        if label not in best or lo > best[label][0]:
            best[label] = (lo, hi, D, graph6(B), t.tolist(), n, clique)
    ratio = (cap-hi)/D
    label = "least certified gap divided by D"
    if label not in best or ratio < best[label][0]:
        best[label] = (ratio, (cap-lo)/D, D, graph6(B), t.tolist(), n, clique)

def star(B, v, score, pinned):
    # Exact maximum-weight neighborhood at v, all other edges fixed.
    # A forbidden neighborhood contains some K4. Branch on which vertex
    # of that K4 to omit; scores are Python integers from an integer Gram.
    t = len(B)
    pos = sum(1<<j for j in range(t) if j!=v and score[j]>0)
    fixed = sum(1<<j for j in range(pinned) if v<pinned and B[v,j] and score[j]>0)
    if v<pinned:
        pos &= ~((1<<pinned)-1) | fixed
    H = B.copy()
    H[v,:] = H[:,v] = 0
    forb = list({sum(1<<i for i in q) for q in cliques(H,4)})
    forb = [q for q in forb if q&pos == q]
    def vertices(m):
        while m:
            b = m & -m
            yield b.bit_length()-1
            m ^= b
    forb.sort(key=lambda q: (4-(q&fixed).bit_count(),
                             -min((score[i] for i in vertices(q & ~fixed)),default=0)))
    memo = {}
    def solve(m):
        if m in memo:
            return memo[m]
        for q in forb:
            if q&m == q:
                candidates = sorted(vertices(q & ~fixed),key=score.__getitem__)
                assert candidates
                answer = None
                for j in candidates:
                    if answer is not None and score[j] >= answer[0]:
                        break
                    cost, out = solve(m ^ (1<<j))
                    item = (score[j]+cost, out)
                    if answer is None or item[0]<answer[0]:
                        answer = item
                memo[m] = answer
                return answer
        memo[m] = (0,m)
        return memo[m]
    _, m = solve(pos)
    row = np.array([(m>>j)&1 for j in range(t)],dtype=np.int8)
    assert sum(int(score[j])*(int(row[j])-int(B[v,j])) for j in range(t))>=0
    B[v,:] = B[:,v] = row

def integerize(z, scale=1200):
    return np.rint(z*(scale/max(z))).astype(np.int64)

def run(h, trial):
    B,k = seed(h,trial)
    stats["starts "+str(h)] += 1
    init = (np.ones(h) if trial%4==0 else rng.uniform(.25,1,h))
    t = integerize(init)
    for it in range(12):
        audit(B,t)
        z = t/np.linalg.norm(t)
        a,V = np.linalg.eigh(B*np.outer(z,z))
        if np.maximum(a,0) @ np.maximum(a,0) > .5625000000001:
            for u in (10**5,10**7,10**9):
                audit(B,integerize(z,u))
        _, Q = gram(V,a,1)
        score = t.astype(object)[:,None]*Q*t
        # First protect the Ramsey seed while improving the rest of the
        # graph; then do unrestricted star moves, including on the seed.
        pin = k if it < 5 else 0
        B[score<=0] = 0
        old = B.copy()
        for v in rng.permutation(h):
            star(B,int(v),list(score[v]),pin)
            stats["exact_star_optimizations"] += 1
        audit(B,t)
        _,U = np.linalg.eigh((B*Q).astype(float))
        zn = np.abs(U[:,-1])
        zn /= np.linalg.norm(zn)
        tn = integerize(zn)
        audit(B,tn)
        if it < 5:
            # Restart a little inside the simplex to sample non-collapsed cores.
            tn = integerize(np.sqrt(.86*zn**2 + .14/h))
        if it>=5 and np.array_equal(old,B) and np.array_equal(t,tn):
            break
        t = tn
    stats["completed"] += 1

for trial in range(30):
    for h in (11,14,17,20,12):
        if clock()-start > 225:
            break
        run(h,trial)
    if clock()-start > 225:
        break
print("counts",dict(stats),"seconds",round(clock()-start,1))
for label,(lo,hi,D,g,t,n,cl) in best.items():
    print(label, "interval numerators / 10^12", (lo*10**12).__floor__(),
          (hi*10**12).__ceil__(), "D/n^2",str(D),"graph6",repr(g),
          "t",t,"n",n,"clique",cl)
```
