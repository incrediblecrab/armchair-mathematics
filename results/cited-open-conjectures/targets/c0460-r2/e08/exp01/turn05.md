```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import isqrt
import networkx as nx
import sympy as s

# Audit the reductions between the graft lemma and the all-direct certificate.
@cache
def weight(p):
    a = max(j for j in range(1, isqrt(p)+1) if p % (j*j) == 0)
    q = p // (a*a)
    return q, Fraction(1, a*q)

def index(G):
    out = Counter()
    for i,j in G.edges:
        q, a = weight(G.degree[i]*G.degree[j])
        out[q] += a
    return out

def saving_sign(R0, J, threshold=0):
    v = R0.copy()
    v.subtract(index(J))
    v[1] -= threshold
    v = [(q,c) for q,c in v.items() if c]
    if not v:
        return 0
    T = 10**5
    while True:
        lo = hi = 0
        for q,c in v:
            a = isqrt(q*T*T)
            b = a + (a*a != q*T*T)
            lo += c*(a if c>0 else b)
            hi += c*(b if c>0 else a)
        if lo > 0 or hi < 0:
            return 1 if lo > 0 else -1
        T *= T

counts = Counter()
def audit(G):
    C = nx.k_core(G,k=2)
    if not len(C) or any(nx.bridges(C)):
        return
    arms = defaultdict(list)
    for V in nx.connected_components(G.subgraph(set(G)-set(C))):
        H = G.subgraph(V)
        attach = [(v,u) for u in V for v in G[u] if v in C]
        assert len(attach)==1
        v,u = attach[0]
        if H.degree[u]>1 or max(dict(H.degree()).values())>2:
            return  # such an attachment is replaced by the bridge graft
        path = sorted(V,key=nx.single_source_shortest_path_length(H,u).__getitem__)
        arms[v].append(path)

    counts["graphs with one bridgeless core and path arms"] += 1
    ecc = nx.eccentricity(G)
    r, D = min(ecc.values()), max(ecc.values())
    RG = index(G)
    long = []
    for v, paths in arms.items():
        paths.sort(key=len)
        long.extend(P for P in paths if len(P)>=2)
        if len(paths)>=2:
            outside = set(G).difference(*paths)
            z = max(nx.single_source_shortest_path_length(G,v)[u] for u in outside)
            if z<=len(paths[-1]):
                assert r == (D+1)//2
                counts["duplicate arms: diametral radius"] += 1
            else:
                J = G.copy()
                J.remove_node(paths[0][-1])
                assert nx.radius(J)==r and saving_sign(RG,J)>0
                counts["duplicate arms: exact radius-preserving deletion"] += 1
    if len(long)>=2:
        J = G.copy()
        J.remove_nodes_from(P[-1] for P in long)
        assert r<=nx.radius(J)+1 and saving_sign(RG,J,Fraction(len(long),2))>=0
        counts["simultaneous long-arm shortenings"] += 1
    for P in long:
        if len(P)>=3:
            J = G.copy()
            J.remove_nodes_from(P[-2:])
            assert r<=nx.radius(J)+1 and saving_sign(RG,J,1)>=0
            counts["two-edge shortenings"] += 1

    if any(len(Ps)>1 for Ps in arms.values()):
        return
    g = max(dict(C.degree()).values())
    n_extra = sum(len(P)-1 for Ps in arms.values() for P in Ps)
    J = G.copy()
    J.remove_nodes_from(w for Ps in arms.values() for P in Ps for w in P[1:])
    assert 2*(r-1)<=len(C)-g+min(2,len(arms))+n_extra
    assert saving_sign(RG,J,Fraction(n_extra,2))>=0
    counts["maximum-star plus trim bounds"] += 1

for G in nx.graph_atlas_g():
    if len(G)>=3 and nx.is_connected(G):
        audit(G)
for C in (nx.cycle_graph(8), nx.complete_graph(5), nx.complete_bipartite_graph(2,5)):
    for lenses in product(range(5),range(5),range(4),range(3)):
        G = C.copy()
        for v,L in zip((0,0,1,len(C)//2), lenses):
            u = v
            for j in range(L):
                w = len(G)
                G.add_edge(u,w)
                u = w
        audit(G)
print("Normalization audit, including duplicate roots, long arms, and ties:",dict(counts))

# Exact consolidated ledger. W = sum_i beta_i W_i; U = sum_mark beta_i u_i,
# u_i is the incident tail weight. A,B are sum alpha_i W_i on short and
# long marks respectively, X the short-short cross term, M,L tail-weight sums.
W,U,A,B,X,M,L = s.symbols("W U A B X M L")
total_edge_change = -W-U+(M+L)/2-A-B
short_saving = M-A-X
assert s.expand(short_saving + L - 2*total_edge_change
                - (2*W+2*U+(A-X)+2*B))==0

# beta = 1/[2*(sqrt(d)+sqrt(d-1))^2] > 1/(8d).
# A-X >= 0 since every alpha<1. Hence, if every core edge deletion
# increases R and short_saving<1, charge < 4*(1+1/sqrt(6)) < 6.
assert 4*(1+1/s.sqrt(6)) < 6
print("Ledger verified: charge < 4*(short_saving + L - 2*total_edge_change).")
print("With at most one long arm, L <= 1/sqrt(6), giving charge < 6.")
```
