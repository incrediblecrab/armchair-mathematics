```python
import networkx as nx
from itertools import permutations

G = nx.Graph()
for i in range(8):
    G.add_edges_from([(i,(i+1)%8), (i,8+i), (8+i,8+(i+2)%8)])

def faces(emb):
    seen = set()
    for a in emb:
        for b in emb[a]:
            if (a,b) not in seen:
                yield emb.traverse_face(a,b,seen)

for name,x,y,L,R,rails in [
    ('spoke',0,8,(1,7),(10,14),((1,2,10),(7,6,14))),
    ('outer',0,1,(7,8),(9,2),((7,15,9),(8,10,2))),
    ('inner',8,10,(0,14),(2,12),((0,1,2),(14,12))),
]:
    H = G.copy()
    H.remove_nodes_from([x,y])
    assert set(G[x])-{y}==set(L) and set(G[y])-{x}==set(R)
    for i,path in enumerate(rails):
        assert nx.is_path(H,path) and (path[0],path[-1])==(L[i],R[i])
    assert set(rails[0]).isdisjoint(rails[1])
    connectors = (nx.shortest_path(H,a,b) for a in rails[0] for b in rails[1])
    rung = min(connectors,key=len)
    assert set(rung[1:-1]).isdisjoint(rails[0]+rails[1])

    # The apex forces the four ports onto one face; its rotation records their order.
    A = H.copy()
    A.add_edges_from((16,v) for v in L+R)
    planar, emb = nx.check_planarity(A)
    assert planar
    emb.check_structure()
    port_order = list(emb.neighbors_cw_order(16))
    target = L+(R[1],R[0])
    def cyclic(order, candidate):
        t = tuple(order)*2
        return any(t[i:i+4]==candidate for i in range(4))
    assert cyclic(port_order,target) or cyclic(port_order,target[::-1])
    print(name,"disk port order",port_order,"rails",rails,"rung",rung)

    # In the reversed matching, these rails and three retained rungs
    # should alone form a subdivision of K3,3 at every tested odd length.
    for m in (3,5,7,9):
        S = nx.Graph()
        for h in range(m):
            for p in rails + ((rung,) if h<3 else ()):
                nx.add_path(S,[(h,v) for v in p])
            S.add_edges_from(((h,r),((h+1)%m,l)) for r,l in zip(R,reversed(L)))
        while any(d==2 for _,d in S.degree()):
            v = next(v for v,d in S.degree() if d==2)
            a,b = list(S[v])
            assert not S.has_edge(a,b)
            S.remove_node(v)
            S.add_edge(a,b)
        assert nx.is_isomorphic(S,nx.complete_bipartite_graph(3,3))
    print("reversed matching: three-rung K3,3 subdivision verified",flush=True)
```
