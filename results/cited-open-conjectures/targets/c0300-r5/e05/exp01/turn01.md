```python
import itertools
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Start with the pair explicitly identified as needing a joint witness.
spec = {"A": (b"IqMAHGQAW", (5, 2, 3, 6)),
        "B": (b"Gr`HOk", (4, 2, 3, 5))}
patch, layouts = {}, {}

def dihedral(t):
    return {s[i:] + s[:i] for s in (t, t[::-1]) for i in range(4)}

for name, (g6, given) in spec.items():
    parent = nx.from_graph6_bytes(g6)
    planar, emb = nx.check_planarity(parent)
    assert planar and parent.has_edge(0, 1)
    def after(v, u):
        a = list(emb.neighbors_cw_order(v))
        i = a.index(u)
        return a[i+1:] + a[:i]
    boundary = tuple(after(0, 1) + after(1, 0))
    assert given in dihedral(boundary), (name, boundary, given)
    H = parent.copy()
    H.remove_nodes_from([0, 1])
    H = nx.relabel_nodes(H, {v: v-2 for v in H})
    patch[name] = H
    autos = list(nx.isomorphism.GraphMatcher(H, H).isomorphisms_iter())
    def canonical(t):
        return min(tuple(a[v] for v in t) for a in autos)
    orders = dihedral(tuple(v-2 for v in given))
    # A rectangle's cyclic boundary is (L0,L1,R1,R0).
    layouts[name] = sorted({canonical((a,b,d,c)) for a,b,c,d in orders})
    print(name, "parent boundary", boundary, "inequivalent layouts",
          [tuple(v+2 for v in t) for t in layouts[name]])

@cache
def rows(name, ports):
    H = patch[name]
    edges = [(1 << a) | (1 << b) for a,b in H.edges]
    out = []
    for m in range(1 << len(H)):
        if any(m & e == e for e in edges):
            continue
        a,b,c,d = [(m >> v) & 1 for v in ports]
        out.append((m, a+2*b, c+2*d,
                    tuple(i for i in range(len(H)) if m >> i & 1)))
    return out

def graph(motif, k):
    seq = motif*k
    off = np.cumsum([0]+[len(patch[s]) for s,t in seq]).tolist()
    G = nx.Graph()
    G.add_nodes_from(range(off[-1]))
    for j,(s,t) in enumerate(seq):
        G.add_edges_from((off[j]+u, off[j]+v) for u,v in patch[s].edges)
        h = (j+1) % len(seq)
        for b in (0,1):
            G.add_edge(off[j]+t[2+b], off[h]+seq[h][1][b])
    return G

def prepare(motif, k):
    n = [len(patch[s]) for s,t in motif]
    off = np.cumsum([0]+n).tolist()
    d = off[-1]

    def oracle(w):
        # T[p,r] maximizes local weight given preceding right mask p
        # and exact current right mask r. Retain the actual subset too.
        tables = []
        for j,(s,t) in enumerate(motif):
            T = {}
            for m,L,R,vs in rows(s,t):
                val = sum(w[off[j]+v] for v in vs)
                key = (val,len(vs),m)
                for p in range(4):
                    if not (p & L) and ((p,R) not in T or key > T[p,R]):
                        T[p,R] = key
            tables.append(T)
        best = None
        for start in range(4):
            dp = {start: (0,0,())}
            for T in tables*k:
                nxt = {}
                for (p,r),(v,sz,m) in T.items():
                    if p in dp:
                        z,h,path = dp[p]
                        cand = (z+v,h+sz,path+(m,))
                        if r not in nxt or cand > nxt[r]:
                            nxt[r] = cand
                dp = nxt
            if start in dp and (best is None or dp[start] > best):
                best = dp[start]
        z,_,path = best
        count = [0]*d
        for j,m in enumerate(path):
            h = j % len(motif)
            for i in range(n[h]):
                count[off[h]+i] += (m >> i) & 1
        return z,tuple(count),path

    def validate_path(path):
        seq = motif*k
        for j,((s,t),m) in enumerate(zip(seq,path)):
            assert all(not ((m >> a & 1) and (m >> b & 1))
                       for a,b in patch[s].edges)
            h = (j+1) % len(seq)
            for b in (0,1):
                assert not ((m >> t[2+b] & 1) and
                            (path[h] >> seq[h][1][b] & 1))
    return d,oracle,validate_path

def integerize(values):
    q = [F(float(x)).limit_denominator(10**7) for x in values]
    D = lcm(*(x.denominator for x in q))
    return [int(D*x) for x in q]

def solve(motif,k):
    d,oracle,validate = prepare(motif,k)
    paths = {}
    def add(w):
        z,c,path = oracle(w)
        paths[c] = path
        return z,c
    add([1]*d)
    for i in range(d):
        add([int(j==i) for j in range(d)])
    for iteration in range(1000):
        C = list(paths)
        b = len(C)
        lp = linprog([0]*d+[1],
                     A_ub=[list(c)+[-1] for c in C], b_ub=np.zeros(b),
                     A_eq=[[1]*d+[0]], b_eq=[1], method="highs-ds")
        assert lp.success, lp.message
        w = lp.x[:d]
        value,cut = add(w)
        if value > lp.fun + 1e-8:
            assert cut not in C
            continue
        # Floating point only proposes certificates. Compare the maximum
        # at integer weights with the minimum integer orbit coverage.
        W = integerize(w)
        assert min(W)>=0 and sum(W)>0
        Z,_,_ = oracle(W)
        target = F(Z,k*sum(W))
        mult = integerize(-lp.ineqlin.marginals)
        assert min(mult)>=0 and sum(mult)>0
        used = [(a,paths[c],c) for a,c in zip(mult,C) if a]
        for a,path,c in used:
            validate(path)
        # Uniformly rotate each path by whole motifs.
        lower = min(F(sum(a*c[i] for a,path,c in used),k*sum(mult))
                    for i in range(d))
        assert lower == target, (motif,k,lower,target)
        return target,W,Z,[(a,path) for a,path,c in used]
    raise RuntimeError("cutting-plane iteration limit")

def independent_mwis(G,weights):
    # Independent verifier: vertex deletion, without terminal masks.
    adj = [sum(1<<j for j in G[i]) for i in G]
    @cache
    def rec(S):
        if not S:
            return 0
        i = max((i for i in G if S>>i & 1),
                key=lambda i:(adj[i]&S).bit_count())
        rest = S ^ (1<<i)
        return max(rec(rest),weights[i]+rec(rest & ~adj[i]))
    return rec(sum(1<<i for i in G if weights[i]))

hist = Counter()
rejected = Counter()
best = {}
for names in ("AB","A","B"):
    for ts in itertools.product(*(layouts[s] for s in names)):
        for twist in (0,1):
            ordered = list(ts)
            if twist:
                a,b,c,d = ordered[-1]
                ordered[-1] = (a,b,d,c)
            motif = tuple(zip(names,ordered))
            for k in (3,5,7):
                G = graph(motif,k)
                assert nx.number_of_selfloops(G)==0 and all(d==3 for _,d in G.degree)
                assert not any(nx.triangles(G).values())
                if not nx.check_planarity(G)[0]:
                    rejected[names,k] += 1
                    continue
                q,W,Z,dist = solve(motif,k)
                hist[names,k,str(q)] += 1
                if names not in best or q < best[names][0]:
                    best[names] = (q,k,motif,W,Z,dist)
                if q < F(3,8):
                    fullW = W*k
                    Z2 = independent_mwis(G,fullW)
                    assert Z2==Z and 8*Z2 < 3*sum(fullW)
                    print("COUNTEREXAMPLE",sorted(G.edges()),fullW,Z2,flush=True)
                    raise SystemExit
print("exact min alpha_w (total weight 1), counts by layout:", sorted(hist.items()))
print("nonplanar, excluded:", sorted(rejected.items()))
for names,(q,k,motif,W,Z,dist) in best.items():
    print("minimum example:",names,k,
          [(s,tuple(v+2 for v in t)) for s,t in motif],
          "q=",str(q),"integer motif weights=",W,"closed maximum=",Z,
          "rotated path multiplicities/local masks=",dist)
```
