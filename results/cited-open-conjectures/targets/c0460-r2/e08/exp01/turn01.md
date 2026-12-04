```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import isqrt
import networkx as nx

# Exact sums in the basis sqrt(q), q squarefree.
@cache
def weight(p):
    s = max(j for j in range(1, isqrt(p) + 1) if p % (j*j) == 0)
    q = p // (s*s)
    return q, Fraction(1, s*q)

def weights(products):
    out = Counter()
    for p in products:
        q, c = weight(p)
        out[q] += c
    return out

def sub(a, b):
    v = a.copy()
    v.subtract(b)
    return Counter({q: c for q, c in v.items() if c})

def sign(v):
    if not any(v.values()):
        return 0
    T = 10**6
    while True:
        lo = hi = Fraction(0)
        for q, c in v.items():
            f = isqrt(q*T*T)
            g = f + (f*f != q*T*T)
            lo += c * (f if c >= 0 else g)
            hi += c * (g if c >= 0 else f)
        if lo > 0 or hi < 0:
            return 1 if lo > 0 else -1
        T *= T

def R(G, edges=None):
    return weights(G.degree[u]*G.degree[v] for u,v in
                   (G.edges if edges is None else edges))

def fmt(v):
    return tuple(sorted((q, str(c)) for q,c in v.items() if c))

counts = Counter()
best = {}
def record(key, value, witness):
    if key not in best or sign(sub(value, best[key][0])) < 0:
        best[key] = value, witness

for idx, G in enumerate(nx.graph_atlas_g()):
    if len(G) < 2 or not nx.is_connected(G):
        continue
    E0 = nx.eccentricity(G)
    r0 = min(E0.values())
    RG = R(G)
    bridges = list(nx.bridges(G))
    if bridges:
        counts["graphs with bridges"] += 1
    for u,v in bridges:
        D = G.copy()
        D.remove_edge(u,v)
        for a,b in ((u,v),(v,u)):
            Aset = nx.node_connected_component(D,a)
            A = D.subgraph(Aset)
            B = D.subgraph(set(D)-Aset)
            da = nx.single_source_shortest_path_length(A,a)
            x, y = max(da.values()), nx.eccentricity(B,b)
            if x > y:
                continue
            counts["oriented shallow sides (both orientations for ties)"] += 1
            both = A.number_of_edges() >= len(A) and B.number_of_edges() >= len(B)
            if both:
                counts["two cyclic sides"] += 1
            K = A.copy()
            K.add_edge(a,-1)
            local = R(G, list(A.edges) + [(a,b)])
            correction = sub(weights([G.degree[a]]), weights([G.degree[a]*G.degree[b]]))
            assert not sub(local, sub(R(K), correction))

            P = B.copy()
            P.add_edge(b,a)
            prev = a
            for j in range(1,x+1):
                P.add_edge(prev,-j)
                prev = -j
            E1 = nx.eccentricity(P)
            assert all(E0[w] == E1[w] for w in B)
            assert min(E0[w] for w in A) == E0[a] == E1[a] == y+1
            assert min(E1[w] for w in set(P)-set(B)) == y+1
            assert min(E1.values()) == r0
            RP = R(P)
            gap = sub(RG,RP)
            sg = sign(gap)
            assert sg >= 0
            if both:
                assert P.number_of_edges() < G.number_of_edges()
            counts["strict R decrease" if sg else "unchanged R"] += 1
            counts["strict decrease with two cyclic sides"] += int(both and sg > 0)
            wit = (idx, sorted(G.edges()), (a,b), (x,y), r0, fmt(RG), fmt(RP))
            if sg:
                record("smallest strict R decrease", gap, wit)
            if both:
                record("smallest R decrease with two cyclic sides", gap, wit)
                record("smallest original conjecture margin with two cyclic sides",
                       sub(RG, Counter({1: r0-1})), wit)

print("All connected graph-atlas graphs through order 7:", dict(counts))
print("Radical encoding: (q,c) denotes c*sqrt(q).")
for key,(value,witness) in best.items():
    print(key, fmt(value), "witness=(atlas ID, edges, (a,b), (x,y), radius, R, R'):", witness)
```
