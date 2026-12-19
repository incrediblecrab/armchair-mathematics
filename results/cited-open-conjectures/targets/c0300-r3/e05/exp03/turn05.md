```python
import itertools as it
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

codes = [
    "OqMB?KO?G@?A?B?@?AO?B", "OqMB?KO?GP?A?B?@?AO?B",
    "OhcGGc@?GCc@@@O?_?K?@", "OhcGGc@?G?_@?`?C__K@@",
    "OhcGGc@GI?_@?H?___K?H", "OhcGKCO@GA_@O@??c?G@H",
]

def placements(G):
    for b in sorted(G):
        if G.degree(b) != 3:
            continue
        H = G.copy()
        H.remove_node(b)
        for mid in sorted(G[b]):
            a,c = sorted(set(G[b])-{mid})
            yield (b,), H, (a,mid,c,None,None)
        for a,c in it.combinations(sorted(G[b]),2):
            D = (a,b,c)
            ext = sorted((set(G[a]) | set(G[b]) | set(G[c]))-set(D))
            if G.degree(a)!=3 or G.degree(c)!=3 or G.has_edge(a,c) or len(ext)!=5:
                continue
            H2 = G.copy()
            H2.remove_nodes_from(D)
            for t in it.permutations(ext[1:]):
                if t[0]<t[-1]:
                    yield D, H2, (ext[0],)+t

def build(H,T):
    host = sorted(H)
    h = len(host)
    R = nx.relabel_nodes(H, {v:i for i,v in enumerate(host)})
    nx.add_cycle(R, range(h,h+5))
    ts = tuple(None if v is None else host.index(v) for v in T)
    R.add_edges_from((h+i,u) for i,u in enumerate(ts) if u is not None)
    return R,ts

pop = {}
for n in (18,20):
    for k in (8,16):
        pop[n,k] = np.fromiter((sum(1<<i for i in t)
                                for t in it.combinations(range(n),k)), dtype=np.int32)
idx = np.arange(1<<19,dtype=np.int32)

def tight_subsets(R):
    n = len(R)
    dp = np.empty(1<<n, dtype=np.int8)
    dp[0] = 0
    for i in range(n):
        k = 1<<i
        keep = (k-1) & ~sum(1<<j for j in R[i] if j<i)
        dp[k:2*k] = np.maximum(dp[:k], 1+dp[idx[:k] & keep])
    rim = 31<<(n-5)
    sizes, enclosing = [], []
    for k in (8,16):
        masks = pop[n,k]
        exact = masks[8*dp[masks].astype(np.int16)==3*k]
        if len(exact):
            sizes.append(k)
            if np.any((exact & rim)==rim):
                enclosing.append(k)
    return tuple(sizes),tuple(enclosing)

A3 = tuple(it.combinations(range(8),6))
B3 = tuple(it.combinations(range(8),4))
def color(R,ts,zero):
    n = len(R)
    h = n-5
    def var(i,c):
        return 8*i+c+1
    with Solver(name="g3") as sol:
        for i in range(n):
            for cs in A3:
                sol.add_clause([var(i,c) for c in cs])
            for cs in B3:
                sol.add_clause([-var(i,c) for c in cs])
        for i,j in R.edges:
            for c in range(8):
                sol.add_clause([-var(i,c),-var(j,c)])
        for i,mask in ((h,7),(h+1,56)):
            for c in range(8):
                sol.add_clause([var(i,c) if mask>>c&1 else -var(i,c)])
        if zero:
            # Positive deficit iff the blocked positions contain three
            # consecutive positions, the complement of an adjacent pair.
            for i in range(5):
                t = [ts[(i+j)%5] for j in range(3)]
                if None not in t:
                    for c in range(8):
                        sol.add_clause([-var(u,c) for u in t])
        sol.conf_budget(6000)
        ok = sol.solve_limited()
        if ok is not True:
            return ("unsat" if ok is False else "budget"),None
        chosen = set(sol.get_model())
    m = [sum(1<<c for c in range(8) if var(i,c) in chosen) for i in range(n)]
    assert all(x.bit_count()==3 for x in m)
    assert all(m[i]&m[j]==0 for i,j in R.edges)
    ds = []
    for c in range(8):
        A = {i for i,u in enumerate(ts) if u is None or not (m[u]>>c&1)}
        cap = max((2 for i,j in it.combinations(A,2) if (i-j)%5 in (2,3)),
                  default=int(bool(A)))
        ds.append(2-cap)
    assert sum(ds)<=1 and (not zero or sum(ds)==0)
    return "sat",sum(ds)

stats = Counter()
for ci,code in enumerate(codes):
    G = nx.from_graph6_bytes(code.encode())
    local = Counter()
    for D,H,T in placements(G):
        R,ts = build(H,T)
        if not nx.check_planarity(R)[0]:
            continue
        sizes,enclosing = tight_subsets(R)
        # If Q contains the rim and alpha(Q)=3|Q|/8, then
        # 2-alpha(C5[A]) >= 2 + |I intersect (Q-rim)| - alpha(Q).
        # Exact host marginals make its expectation at least 1/8.
        kind = "vertex" if len(D)==1 else "path"
        status,d = color(R,ts,not enclosing)
        first = status
        if not enclosing and status!="sat":
            status,d = color(R,ts,False)
        if enclosing and status=="sat":
            assert d==1
        stats[kind,sizes,enclosing,first,status,d] += 1
        local[kind,status,d] += 1
    print("core",ci,"(kind, coloring status, total deficit over 8 colors)",dict(local),flush=True)

print("labeled placements (kind, induced tight sizes, tight sizes containing rim,"
      " first SAT status, final SAT status, total deficit over 8 colors):")
for row,count in sorted(stats.items(), key=lambda z:repr(z[0])):
    print(row,count)
```
