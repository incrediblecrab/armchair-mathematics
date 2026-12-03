```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt
import networkx as nx
import sympy as sp

# All-length certificate without enumerating length vectors.
# For t inserted vertices, R = R0 + t/2 - sum(delta on stretched edges),
# delta(u,v) = (1/sqrt(2)-1/sqrt(du))*(1/sqrt(2)-1/sqrt(dv)).
# If the base has a spanning tree of diameter D, the subdivision has one
# of diameter <= D+t: stretch tree edges and attach each non-tree thread's
# interior as a pendant path at one endpoint. Contracting the t new vertices
# recovers the original tree. Thus R-r+1 >= R0-sum(delta_+)+(1-D)/2.

def certificate(G):
    ds = dict(nx.all_pairs_shortest_path_length(G))
    # Minimize spanning-tree diameter over vertex and edge centers.
    D = min(2*max(row.values()) for row in ds.values())
    for u,v in G.edges:
        D = min(D, 1+2*max(min(ds[u][w],ds[v][w]) for w in G))
    C = Counter({4: 1-D})
    for u,v in G.edges:
        a,b = G.degree(u),G.degree(v)
        if (a-2)*(b-2)>0:
            C[2*a] += 1
            C[2*b] += 1
            C[4] -= 1
        else:
            C[a*b] += 1
    return tuple(sorted((p,m) for p,m in C.items() if m)),D

S = 10**30
@lru_cache(None)
def bounds(sig):
    lo = hi = 0
    for p,m in sig:
        a = isqrt(S*S//p)
        b = a+int(p*a*a!=S*S)
        lo += min(m*a,m*b)
        hi += max(m*a,m*b)
    return lo,hi

@lru_cache(None)
def exact(sig):
    return sum((m/sp.sqrt(p) for p,m in sig),sp.Integer(0))

def compare(x,y):
    C = Counter(dict(x))
    C.subtract(dict(y))
    sig = tuple(sorted((p,m) for p,m in C.items() if m))
    lo,hi = bounds(sig)
    if lo>0: return 1
    if hi<0: return -1
    return int(sp.sign(sp.simplify(exact(sig))))

def summarize(records):
    signs = Counter()
    best = None
    for sig,D,tag in records:
        signs[compare(sig,())] += 1
        if best is None or compare(sig,best[0])<0:
            best = sig,D,tag
    sig,D,tag = best
    print("base graphs:",sum(signs.values()),"all-length bound sign counts:",dict(signs))
    print("smallest certified lower bound:",exact(sig),"tree diameter:",D,"base:",tag)
    return tag

atlas = []
for i,G in enumerate(nx.graph_atlas_g()):
    if len(G)>=2 and nx.is_connected(G):
        atlas.append((*certificate(G),i))
print("All connected atlas topologies on 2 through 7 vertices:")
summarize(atlas)

# Four external ports are joined to four rim sites of a wheel. Independently
# choose every possible shortcut between ports and every possible pendant tip.
def core(h,shortcuts,tips):
    G = nx.cycle_graph(h)
    G.add_edges_from((h,i) for i in range(h))
    port = [h+1+i for i in range(4)]
    G.add_edges_from((i*h//4,p) for i,p in enumerate(port))
    G.add_edges_from(e for j,e in enumerate(combinations(port,2)) if shortcuts>>j&1)
    G.add_edges_from((p,h+5+i) for i,p in enumerate(port) if tips>>i&1)
    return G

for h in (10,12,16,24):
    records = []
    for shortcuts in range(64):
        for tips in range(16):
            G = core(h,shortcuts,tips)
            records.append((*certificate(G),(h,shortcuts,tips)))
    print("Four-port wheel, rim size",h)
    tag = summarize(records)

    # Independent check on a fully specified unequal stretch of the worst base.
    G = core(*tag)
    H = nx.Graph()
    H.add_nodes_from(G)
    nxt = max(G)+1
    for j,(u,v) in enumerate(sorted(tuple(sorted(e)) for e in G.edges)):
        L = (1,1,2,3,7)[j%5]
        nx.add_path(H,[u,*range(nxt,nxt+L-1),v])
        nxt += L-1
    r = nx.radius(H)
    W = Counter(H.degree(u)*H.degree(v) for u,v in H.edges)
    M = W.copy()
    M[4] -= 2*(r-1)
    margin = tuple(sorted((p,m) for p,m in M.items() if m))
    assert compare(margin,certificate(G)[0])>=0
    print("explicit stretch (n,r,edge-product counts,actual margin):",
          (len(H),r,sorted(W.items()),exact(margin)))
```
