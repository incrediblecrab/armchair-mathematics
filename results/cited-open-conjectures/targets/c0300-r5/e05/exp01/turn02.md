```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

def embedding(G):
    ok, E = nx.check_planarity(G)
    assert ok
    return E

def dual(G):
    E = embedding(G)
    face = {}
    seen = set()
    for u in G:
        for v in E.neighbors_cw_order(u):
            if (u,v) not in seen:
                walk = E.traverse_face(u,v,seen)
                f = len(face)//3
                assert len(walk) == 3
                for a,b in zip(walk,walk[1:]+walk[:1]):
                    face[a,b] = f
    D = nx.Graph()
    D.add_edges_from((face[u,v],face[v,u]) for u,v in G.edges)
    return D

# All simple sphere triangulations are generated from K4 by vertex splits
# inverse to contractible-edge contractions. Do not filter intermediate orders.
level = [nx.complete_graph(4)]
parents = []
for n in range(5,11):
    buckets = {}
    for G in level:
        E = embedding(G)
        for v in G:
            ns = list(E.neighbors_cw_order(v))
            for i,j in combinations(range(len(ns)),2):
                H = G.copy()
                H.remove_edges_from((v,x) for x in ns[j+1:]+ns[:i])
                H.add_edges_from((n-1,x) for x in ns[j:]+ns[:i+1]+[v])
                key = nx.weisfeiler_lehman_graph_hash(H)
                pool = buckets.setdefault(key,[])
                if not any(nx.is_isomorphic(H,J) for J in pool):
                    pool.append(H)
    level = [H for pool in buckets.values() for H in pool]
    assert len(level) == {5:1,6:2,7:5,8:14,9:50,10:233}[n]
    for T in level:
        if min(d for _,d in T.degree) >= 4:
            D = dual(T)
            assert all(d==3 for _,d in D.degree) and not any(nx.triangles(D).values())
            parents.append(D)
assert len(parents)==21

def g6(G):
    return nx.to_graph6_bytes(G,nodes=sorted(G),header=False).strip().decode()

ab = [nx.from_graph6_bytes(s) for s in (b"IqMAHGQAW",b"Gr`HOk")]
parents = ab + sorted([G for G in parents if not any(
    len(G)==len(H) and nx.is_isomorphic(G,H) for H in ab)],key=lambda G:(len(G),g6(G)))
for L in (12,16):
    G = nx.Graph()
    for i in range(L):
        G.add_edges_from([(i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)])
    parents.append(G)
assert len(parents)==23
# Decode the printed graph6 before doing anything label-dependent.
codes = [g6(G) for G in parents]
parents = [nx.from_graph6_bytes(s.encode()) for s in codes]
print("parents in index order:",repr(codes),flush=True)

def automorphisms(G):
    return list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())

def edge_patches(G):
    autos = automorphisms(G)
    E = embedding(G)
    def after(v,u):
        ns = list(E.neighbors_cw_order(v))
        i = ns.index(u)
        return ns[i+1:]+ns[:i]
    for u,v in sorted(tuple(sorted(e)) for e in G.edges):
        if (u,v) != min(tuple(sorted((a[u],a[v]))) for a in autos):
            continue
        bd = tuple(after(u,v)+after(v,u))
        V = sorted(set(G)-{u,v})
        H = nx.relabel_nodes(G.subgraph(V),dict(zip(V,range(len(V)))),copy=True)
        bd = tuple(V.index(x) for x in bd)
        reps = {}
        aut = automorphisms(H)
        for bs in (bd,bd[::-1]):
            for h in range(4):
                a,b,c,d = bs[h:]+bs[:h]
                t = (a,b,d,c)
                orbit = min(tuple(f[x] for x in t) for f in aut)
                reps[orbit] = min(t,reps.get(orbit,t))
        yield (u,v),H,sorted(reps.values())

def integerize(xs):
    fs = [F(float(x)).limit_denominator(10**6) for x in xs]
    den = lcm(*(x.denominator for x in fs))
    return [int(den*x) for x in fs]

def local_opt(H):
    n = len(H)
    sets = list(nx.find_cliques(nx.complement(H)))
    M = np.zeros((len(sets),n),dtype=np.int8)
    for i,S in enumerate(sets):
        M[i,S] = 1
    lp = linprog(-np.ones(n),A_ub=M,b_ub=np.ones(len(sets)),method="highs-ds")
    assert lp.success
    W = integerize(lp.x)
    y = integerize(-lp.ineqlin.marginals)
    assert min(W)>=0 and min(y)>=0 and sum(W) and sum(y)
    z = max(sum(W[v] for v in S) for S in sets)
    q = F(z,sum(W))
    coverage = [0]*n
    for m,S in zip(y,sets):
        if m:
            for v in S:
                coverage[v] += m
    assert F(min(coverage),sum(y)) == q
    return q,W

def mask_transfer(H,t,W):
    n = len(H)
    adj = [sum(1<<j for j in H[i]) for i in range(n)]
    @cache
    def mw(S):
        if not S:
            return 0
        b = S & -S
        i = b.bit_length()-1
        return max(mw(S^b),W[i]+mw((S^b)&~adj[i]))
    inside = sum(1<<i for i in H if i not in t and W[i])
    T = {}
    for m in range(16):
        vs = [t[i] for i in range(4) if m>>i&1]
        if any(H.has_edge(a,b) for a,b in combinations(vs,2)):
            continue
        S = inside
        for v in vs:
            S &= ~adj[v]
        z = sum(W[v] for v in vs)+mw(S)
        for p in range(4):
            if not (p & (m&3)):
                key = (p,m>>2)
                T[key] = max(z,T.get(key,-1))
    return T

def closed(T,k):
    dp = {(a,a):0 for a in range(4)}
    for _ in range(k):
        nxt = {}
        for (start,p),val in dp.items():
            for r in range(4):
                if (p,r) in T:
                    key = (start,r)
                    nxt[key] = max(nxt.get(key,-1),val+T[p,r])
        dp = nxt
    return max(v for (a,b),v in dp.items() if a==b)

def rails(H,t):
    # Two disjoint tracks, plus connectedness, give a ladder rung minor.
    # Opposite linkage cannot occur inside the disk in this cyclic order.
    J = H.copy()
    J.add_edges_from([(-1,t[0]),(-1,t[1]),(-2,t[2]),(-2,t[3])])
    paths = list(nx.node_disjoint_paths(J,-1,-2))
    if len(paths)<2:
        return False
    assert {tuple([p[1],p[-2]]) for p in paths}=={(t[0],t[2]),(t[1],t[3])}
    return True

npatch = nlayout = 0
norails, unresolved = [], []
patchhist, bounds, opt, remain = Counter(),Counter(),Counter(),Counter()
for pid,G in enumerate(parents):
    for edge,H,layouts in edge_patches(G):
        npatch += 1
        assert nx.is_connected(H)
        qp,Wp = local_opt(H)
        patchhist[str(qp)] += 1
        cache1 = {}
        for t in layouts:
            nlayout += 1
            if not rails(H,t):
                norails.append((pid,edge,t))
            # Period-one independent rows lift to every k, with closure.
            # H itself supplies the opposing bound. These auxiliary graphs
            # are not candidates and need not themselves be triangle-free.
            extra = tuple(sorted(tuple(sorted(e)) for e in zip(t[:2],t[2:])))
            if extra not in cache1:
                J = H.copy()
                J.add_edges_from(extra)
                cache1[extra] = local_opt(J)
            q1,W1 = cache1[extra]
            bounds[str(q1),str(qp)] += 1
            T1,Tp = mask_transfer(H,t,W1),mask_transfer(H,t,Wp)
            for k in (3,5,7):
                ub = min(F(closed(T,k),k*sum(W)) for T,W in ((T1,W1),(Tp,Wp)))
                assert q1 <= ub <= qp
                if q1 == ub:
                    opt[k,str(ub)] += 1
                else:
                    remain[k,str(q1),str(ub)] += 1
                    if k==3:
                        unresolved.append((pid,edge,t,str(q1),str(ub)))
assert npatch==138
print("patches, oriented layouts modulo patch automorphism:",npatch,nlayout)
print("layouts without disjoint tracks:",len(norails),norails[:12])
print("unclosed patch optima:",sorted(patchhist.items()))
print("period-one vs patch bounds:",sorted(bounds.items()))
print("exact cyclic optima already matched:",sorted(opt.items()))
print("unmatched bounds after closed transfer:",sorted(remain.items()))
print("first unmatched descriptors (ports indexed in increasing surviving order):",
      unresolved[:12])
```
