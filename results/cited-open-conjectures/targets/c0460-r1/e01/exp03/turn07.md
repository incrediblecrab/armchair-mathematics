```python
from collections import Counter
from itertools import product
from math import isqrt
import networkx as nx

# For a path quotient, it need not be the FIRST or LAST long thread that
# dominates the short blocks. Test a diameter-midpoint criterion instead.
# B is the largest intrinsic diameter of a short component; M is the sum
# of ALL thread lengths. Quotient degrees count parallel threads separately.
def instance(kind, blocktypes, lengths):
    G = nx.Graph()
    blocks = []
    for t in blocktypes:
        if t == "fan":
            F = nx.path_graph(10)
            F.add_edges_from((10,i) for i in range(10))
            ports = (0,9)
        elif t == "ring":
            F = nx.cycle_graph(8)
            ports = (0,3)
        elif t == "tip":
            F = nx.path_graph(6)
            ports = (2,2)
        else:
            F = nx.empty_graph(1)
            ports = (0,0)
        base = len(G)
        G.add_nodes_from(base+v for v in F)
        G.add_edges_from((base+u,base+v) for u,v in F.edges)
        blocks.append((base+ports[0],base+ports[1],nx.diameter(F)))
    T = [(0,1),(1,2),(2,3)]
    if kind != "path":
        T.append((3,0))
    if kind == "branched":
        T.append((3,0))
    for (i,j),L in zip(T,lengths,strict=True):
        u,v = blocks[i][1],blocks[j][0]
        nx.add_path(G,[u,*range(len(G),len(G)+L-1),v])
    return G,max(b for _,_,b in blocks)

S = 10**24
stats = Counter()
examples = {}
for kind in ("path","circle","branched"):
    for blocks in (("point",)*4, ("ring","point","fan","tip"),
                   ("tip","ring","ring","tip"), ("fan","tip","fan","ring")):
        for i,j,z in product((2,5,11),(2,4,10),(0,1)):
            lens = [i,j,3+z]
            if kind != "path": lens.append(2+z)
            if kind == "branched": lens.append(5-z)
            for shift in range(len(lens)):
                L = lens[shift:]+lens[:shift]
                G,B = instance(kind,blocks,L)
                ds = dict(nx.all_pairs_shortest_path_length(G))
                ecc = [max(row.values()) for row in ds.values()]
                r,D,M = min(ecc),max(ecc),G.number_of_edges()
                W = Counter(G.degree(u)*G.degree(v) for u,v in G.edges)
                Rlo = sum(v*isqrt(S*S//p) for p,v in W.items())
                assert Rlo > S*(r-1)
                stats[kind,"total positive"] += 1
                if kind == "path":
                    assert D>=max(L)
                    if D>=2*B+2:
                        assert r==(D+1)//2
                        stats[kind,"midpoint criterion applies"] += 1
                        if min(L[0],L[-1])<B:
                            stats[kind,"including a short terminal thread"] += 1
                    elif r>(D+1)//2:
                        stats[kind,"strict radius drift below criterion"] += 1
                elif kind == "circle":
                    # Local port distances in the indicated short components.
                    d = sum({"point":0,"tip":0,"fan":2,"ring":3}[t] for t in blocks)
                    circumference = sum(L)+d
                    if max(L)>=2*B+1:
                        assert r==circumference//2
                        stats[kind,"longest-thread criterion applies"] += 1
                else:
                    # In a cut-open spanning tree, any diameter avoids at
                    # least one incident arm at a quotient branch vertex.
                    q = (min(L)-1)//2
                    assert 2*r<=M-q+1
                    stats[kind,"cut-tree bound"] += 1
                key = kind,blocks
                if key not in examples or r-examples[key][2]>0:
                    examples[key] = (L,B,r,D,sorted(W.items()))
for kind in ("path","circle","branched"):
    print(kind, {k:v for (s,k),v in stats.items() if s==kind})
    print("sample (lengths,B,r,D,degree-product counts):",
          examples[kind,("ring","point","fan","tip")])
```
