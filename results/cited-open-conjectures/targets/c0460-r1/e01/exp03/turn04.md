```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from math import isqrt
import networkx as nx
import sympy as sp

def signature(C):
    return tuple(sorted((p, m) for p, m in C.items() if m))

def difference(x, y):
    C = Counter(dict(x))
    C.subtract(dict(y))
    return signature(C)

def exact(x):
    return sum((m/sp.sqrt(p) for p, m in x), sp.Integer(0))

@lru_cache(None)
def unit(p, scale):
    a = isqrt(scale*scale//p)
    return a, a + int(a*a*p != scale*scale)

@lru_cache(None)
def sign(x):
    scale = 10**24
    while True:
        lo = hi = 0
        for p, m in x:
            a, b = unit(p, scale)
            lo += min(m*a, m*b)
            hi += max(m*a, m*b)
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        if exact(x).expand() == 0:
            return 0
        scale *= scale

def weights(G):
    deg = dict(G.degree())
    return Counter(deg[u]*deg[v] for u, v in G.edges())

# B is any connected short component with two ports, possibly coincident.
# Cap each port with a disjoint two-edge path. The tips are distance d+4.
# defect = R(capped B) - sqrt(2) - 1 - d/2.
# Equivalently, on closing B by an L-edge thread, defect = R - (L+d)/2.
def capped_defect(G, a, b, d):
    T = G.copy()
    n = len(G)
    T.add_edges_from([(a,n),(n,n+1),(b,n+2),(n+2,n+3)])
    assert nx.shortest_path_length(T,n+1,n+3) == d+4
    C = weights(T)
    C[2] -= 2
    C[4] -= d+2
    return signature(C)

totals = Counter()
best = None
for G in nx.graph_atlas_g():
    n = len(G)
    if n == 0 or not nx.is_connected(G):
        continue
    D = dict(nx.all_pairs_shortest_path_length(G))
    for a,b in combinations_with_replacement(range(n),2):
        d = D[a][b]
        x = capped_defect(G,a,b,d)
        s = sign(x)
        totals[s] += 1
        if s == 0 and d != n-1:
            totals["zero other than a port-to-port path"] += 1
        if s > 0 and (best is None or sign(difference(x,best[0])) < 0):
            best = (x,n,sorted(G.edges()),a,b,d)
print("All connected atlas blocks through 7 vertices, unordered ports with repetition:")
print("defect sign counts:", dict(totals))
print("smallest positive defect:", exact(best[0]), "(n,edges,a,b,d):", best[1:])

# Directly test the circle lower-order formula on high-degree short blocks.
# Every site sees one hub; in the two-hub version even sites see a second
# hub as well. The closing long thread is the sole edge in the quotient loop.
best = None
stats = Counter()
for h in (10,17,32):
    for gap in (1,2):
        last = gap*(h-1)
        for two in (False,True):
            B = nx.path_graph(last+1)
            hub = last+1
            B.add_edges_from((gap*i,hub) for i in range(h))
            if two:
                B.add_edges_from((gap*i,hub+1) for i in range(0,h,2))
            H = nx.diameter(B)
            for a,b in ((0,last),(0,0),(hub,gap*(h//2))):
                d = nx.shortest_path_length(B,a,b)
                delta = capped_defect(B,a,b,d)
                for L in sorted({3,4,2*H+2,2*H+3,4*H+5}):
                    G = B.copy()
                    nx.add_path(G,[a,*range(len(B),len(B)+L-1),b])
                    r = min(max(ds.values()) for _,ds in nx.all_pairs_shortest_path_length(G))
                    C = weights(G)
                    C[4] -= L+d
                    assert sign(difference(signature(C),delta)) == 0
                    drift = r-(L+d)//2
                    assert drift >= 0
                    if L >= 2*H+2:
                        assert drift == 0
                        stats["certified long-thread regime"] += 1
                    elif drift:
                        stats["short thread, radius above cycle radius"] += 1
                    C[4] += L+d-2*(r-1)
                    margin = signature(C)
                    stats["positive actual margin"] += int(sign(margin)>0)
                    stats["total closures"] += 1
                    if best is None or sign(difference(margin,best[0])) < 0:
                        best = (margin,h,gap,two,a,b,L,r,d,H)
print("High-degree one-thread closures:", dict(stats))
print("smallest actual R-r+1:", exact(best[0]), "(h,gap,two,a,b,L,r,d,H):", best[1:])
```
