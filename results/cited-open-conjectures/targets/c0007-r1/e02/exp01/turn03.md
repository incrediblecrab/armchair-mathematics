```python
from itertools import combinations
from collections import Counter
from math import comb
from time import monotonic
from random import Random
from threading import Timer
from pysat.solvers import Solver

start = monotonic()
rng = Random(42203)
seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800", 16)
n = 25
V = tuple(range(n))
pairs = list(combinations(V, 2))
idx = {p:i for i,p in enumerate(pairs)}
base = {p for i,p in enumerate(pairs) if not (seed >> i & 1)}
def pair(x,y):
    return (x,y) if x < y else (y,x)
def adj(B, n):
    N = [set() for _ in range(n)]
    for x,y in B:
        N[x].add(y)
        N[y].add(x)
    return N
def badpaths(order, N):
    rank = {v:i for i,v in enumerate(order)}
    for f in order:
        left = [x for x in N[f] if rank[x] < rank[f]]
        for b in left:
            A = [a for a in left if rank[a] < rank[b]]
            if not A:
                continue
            for e in N[b]:
                if not rank[b] < rank[e] < rank[f]:
                    continue
                for c in N[e]:
                    if not rank[b] < rank[c] < rank[e]:
                        continue
                    for d in N[c]:
                        if rank[c] < rank[d] < rank[e]:
                            for a in A:
                                yield a,b,c,d,e,f
def pedges(path):
    a,b,c,d,e,f = path
    return tuple(pair(x,y) for x,y in ((a,f),(b,f),(b,e),(c,e),(c,d)))
def mask_for(order,B):
    return sum(1 << t for t,(a,b) in enumerate(combinations(order,2)) if pair(a,b) not in B)
def audit(n,m):
    red = {p for t,p in enumerate(combinations(range(n),2)) if m >> t & 1}
    K = sum(all(p in red for p in combinations(S,2)) for S in combinations(range(n),5))
    P = sum(all(p not in red for p in pedges(S)) for S in combinations(range(n),6))
    print("DIRECT AUDIT",n,hex(m),"red K5",K,"/",comb(n,5),"blue AP6",P,"/",comb(n,6),flush=True)
    assert K == P == 0

N = adj(base,n)
bad, = badpaths(V,N)
pivot = pedges(bad)
blockers = {p:[] for p in pivot}
for S in combinations(V,5):
    es = set(combinations(S,2))
    hits = es & base
    assert hits
    if len(hits)==1:
        p = next(iter(hits))
        if p in blockers:
            blockers[p].append(es-{p})
print("blue edges",len(base),"unique AP (1-based)",tuple(x+1 for x in bad),
      "K5s created by recoloring each traversal edge red",
      [len(blockers[p]) for p in pivot],flush=True)

model = None
hist = Counter()
for u in V:
    rem = [v for v in V if v!=u]
    for j in V:
        order = rem[:j]+[u]+rem[j:]
        count = sum(1 for _ in badpaths(order,N))
        hist[count] += 1
        if not count:
            model = mask_for(order,base)
            break
    if model is not None:
        break
print("single-vertex relocation counts (including identity moves):",sorted(hist.items()),flush=True)

def order_search(allowed, window, dropped, seconds):
    limit = min(start+220,monotonic()+seconds)
    B = {p:i for i,p in enumerate(sorted(allowed),1)}
    O = {p:len(B)+1+i for i,p in enumerate(pairs)}
    def lt(x,y):
        return O[x,y] if x<y else -O[y,x]
    clauses = set()
    for S in combinations(V,5):
        clauses.add(tuple(B[p] for p in combinations(S,2) if p in B))
    units = {c[0] for c in clauses if len(c)==1}
    C = [list(c) for c in sorted(clauses) if len(c)<=1 or units.isdisjoint(c)]
    for a,b,c in combinations(V,3):
        x,y,z = O[a,b],O[b,c],O[a,c]
        C.extend(([-x,-y,z],[x,y,-z]))
    C.extend([v] for (i,j),v in O.items() if j-i>window)
    if dropped is not None:
        C.append([-B[dropped]])
    phases = list(O.values())+[v if p in base else -v for p,v in B.items()]
    cuts = rounds = 0
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.set_phases(phases)
        timer = Timer(max(.01,limit-monotonic()),s.interrupt)
        timer.start()
        try:
            while monotonic()<limit:
                ans = s.solve_limited(expect_interrupt=True)
                if ans is not True:
                    return ("conditional UNSAT" if ans is False else "budget"),rounds,cuts,None
                rounds += 1
                pos = set(s.get_model())
                rank = [sum(lt(w,v) in pos for w in V if w!=v) for v in V]
                assert sorted(rank)==list(V)
                order = sorted(V,key=rank.__getitem__)
                blue = {p for p,v in B.items() if v in pos}
                paths = list(badpaths(order,adj(blue,n)))
                if not paths:
                    return "model",rounds,cuts,mask_for(order,blue)
                for P in paths:
                    s.add_clause([-B[e] for e in pedges(P)] +
                                 [-lt(x,y) for x,y in zip(P,P[1:])])
                cuts += len(paths)
            return "budget",rounds,cuts,None
        finally:
            timer.cancel()
            timer.join()

jobs = [(base,w,None,t) for w,t in ((3,8),(8,12),(24,24))]
for p in sorted(pivot,key=lambda e:len(blockers[e])):
    extra = set().union(*blockers[p]) if blockers[p] else set()
    jobs.append((base|extra,4,p,12))
for w in (3,7,24):
    for density in (.10,.30):
        allowed = base | {p for p in pairs if p not in base and rng.random()<density}
        jobs.append((allowed,w,None,20))
for allowed,w,p,seconds in jobs:
    if model is not None or monotonic()-start>=219:
        break
    status,rounds,cuts,model = order_search(allowed,w,p,seconds)
    print("allowed blue",len(allowed),"order window",w,"deleted",p,status,
          "candidate orders/colorings",rounds,"path cuts",cuts,flush=True)

if model is not None:
    audit(25,model)
    n = 26
    E = {p:i for i,p in enumerate(combinations(range(n),2),1)}
    C = [[E[p] for p in combinations(S,2)] for S in combinations(range(n),5)]
    L = R = E
    top = len(E)
    for k in range(3,7):
        U,W = {},{}
        for (i,j),e in E.items():
            if j-i+1<k:
                continue
            for D,T in ((U,[R[h,j] for h in range(i+1,j) if (h,j) in R]),
                        (W,[L[i,h] for h in range(i+1,j) if (i,h) in L])):
                top += 1
                D[i,j] = top
                C.extend(([-top,e],[-top,*T]))
                C.extend([top,-e,-x] for x in T)
        L,R = U,W
    C.extend([-v] for v in L.values())
    old = {p for t,p in enumerate(pairs) if not (model >> t & 1)}
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.set_phases([v if p in old else -v for p,v in E.items()])
        timer = Timer(max(1, min(95,start+282-monotonic())),s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
            print("26 unrestricted DP status",ans,flush=True)
            if ans is True:
                pos = set(s.get_model())
                audit(26,sum(1 << (v-1) for v in E.values() if v not in pos))
            elif ans is False:
                print("26 UNSAT not certified independently; no equality claim",flush=True)
        finally:
            timer.cancel()
            timer.join()
```
