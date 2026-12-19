```python
from collections import Counter
from itertools import combinations
import networkx as nx
import numpy as np

# The paper also uses H^(i) for a copy of G14. Give the sphere
# explicitly so its labeling and the choice of parent are reproducible.
F0 = [(0,1,2),(0,1,7),(0,2,3),(1,2,8),(0,3,4),(0,4,5),
      (0,5,6),(0,6,7),(1,7,9),(1,9,8),(2,3,11),(2,11,10),
      (2,10,8),(3,4,11),(4,11,12),(4,5,12),(5,6,12),(6,12,10),
      (6,10,13),(6,13,7),(7,13,9),(8,9,13),(8,13,10),(10,11,12)]
G = nx.Graph()
inc = Counter(tuple(sorted(e)) for f in F0 for e in combinations(f,2))
G.add_edges_from(inc)
ok,E = nx.check_planarity(G)
assert ok and set(inc.values())=={2} and sorted(v for v in G if G.degree(v)==4)==[3,5,9]
seen=set()
assert {frozenset(E.traverse_face(u,v,seen)) for u in G for v in E[u] if (u,v) not in seen}==set(map(frozenset,F0))
print("G14 graph6",nx.to_graph6_bytes(G.subgraph(sorted(G)).copy() if False else
      nx.from_numpy_array(nx.to_numpy_array(G,nodelist=range(14))),header=False).decode().strip())
pat = [(0,1,0,1),(0,1,0,2),(0,1,2,1)]
weights = (12,24,24)
totprof=Counter()
lowest=None
for h in sorted(G):
    rim=list(E.neighbors_cw_order(h))
    if len(rim)<6:
        continue
    V=sorted(set(G)-{h})
    F=[f for f in F0 if h not in f]
    fm=[sum(1<<v for v in f) for f in F]
    U={0}
    for m in fm:
        U.update([t|m for t in U])
    ts=sorted(U)
    marks=[[i for i,m in enumerate(fm) if t&m==m] for t in ts]
    row=[]
    for j in range(len(rim)):
        path=(rim+rim)[j:j+4]
        if G.has_edge(path[0],path[3]):
            continue
        free=sorted(set(V)-set(path))
        nt=4**len(free)
        A=np.arange(nt,dtype=np.uint32)
        colors={v:(1<<((A>>(2*i))&3)).astype(np.uint8) for i,v in enumerate(free)}
        allbits=(1<<nt)-1
        def pack(z):
            return int.from_bytes(np.packbits(z,bitorder="little").tobytes(),"little")
        pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
        counts=[]
        for p in pat:
            colors.update({v:np.full(nt,1<<k,dtype=np.uint8) for v,k in zip(path,p)})
            rain=[pack(pop[colors[a]|colors[b]|colors[c]]==3) for a,b,c in F]
            passes={}
            for v in free:
                nb=set(G[v])-{h}
                mask=np.bitwise_or.reduce([colors[w] for w in nb])
                passes[v]=pack(pop[mask]>=min(len(nb),3))
            col=[]
            for t,marked in zip(ts,marks):
                good=allbits
                for i in marked:
                    good &= rain[i]
                for v in free:
                    if not(t>>v)&1:
                        good &= passes[v]
                col.append(good.bit_count())
            counts.append(col)
        hist=Counter()
        low=None
        for t,cs in zip(ts,zip(*counts)):
            mask=sum(1<<k for k,x in enumerate(cs) if x)
            hist[mask]+=1
            q=(sum(x*w for x,w in zip(cs,weights)),h,tuple(path),tuple(v for v in V if not(t>>v)&1),cs)
            if low is None or q<low: low=q
            if lowest is None or q<lowest: lowest=q
        totprof.update(hist)
        row.append((path[0],dict(sorted(hist.items())),low[0]))
    print("delete",h,"rim",rim,"markings",len(ts),"start/profile-hist/min-labeled-core-maps",row,flush=True)
print("G14 aggregate",sorted(totprof.items()),"minimum (count,delete,path,S,pinned counts)",lowest)
```
