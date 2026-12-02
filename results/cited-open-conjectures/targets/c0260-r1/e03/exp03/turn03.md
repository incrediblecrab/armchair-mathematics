```python
from itertools import product, combinations
from collections import Counter, deque
import networkx as nx
from pysat.solvers import Minisat22

# Recover a seed with the specified properties, without presuming an unlabelled
# catalogue entry has any particular permutation. No packing tests on substitutes.
def pole(G, a, b, c):
    kept = sorted(set(G) - {a,b,c})
    ix = {v:i for i,v in enumerate(kept)}
    ports = [ix[v] for u in (a,c,b) for v in sorted(set(G[u]) & ix.keys())]
    assert len(ports) == len(set(ports)) == 5
    return nx.relabel_nodes(G.subgraph(kept), ix, copy=True), ports

def assemble(poles, twist):
    G = nx.Graph()
    ends = []
    for H, ports in poles:
        off = len(G)
        G.add_nodes_from(range(off,off+len(H)))
        G.add_edges_from((u+off,v+off) for u,v in H.edges())
        ends.append([v+off for v in ports])
    hub = len(G)
    for i, t in enumerate(twist):
        curr, nxt = ends[i], ends[(i+1)%3]
        G.add_edges_from([(curr[2],nxt[t]), (curr[3],nxt[1-t]), (curr[4],hub)])
    assert all(d == 3 for _,d in G.degree())
    return G

def ring_permutation(G):
    # The crossing edges must form a perfect matching: each vertex has
    # precisely one neighbor on the opposite side of the partition.
    with Minisat22() as s:
        s.add_clause([1])
        for u in G:
            v,w,x = G[u]
            for a,b,c,d in product(range(2),repeat=4):
                if (b!=a)+(c!=a)+(d!=a) != 1:
                    s.add_clause([(1-2*z)*(i+1) for i,z in zip((u,v,w,x),(a,b,c,d))])
        while s.solve():
            m = s.get_model()
            sides = [{v for v in G if (m[v]>0)==b} for b in (True,False)]
            if all(len(side)==17 and nx.is_connected(G.subgraph(side)) for side in sides):
                rings = []
                for side in sides:
                    v = min(side)
                    r = [v, min(side & set(G[v]))]
                    while len(r)<17:
                        r.append(next(iter((side & set(G[r[-1]])) - {r[-2]})))
                    rings.append(r)
                A,B = rings
                return tuple(B.index(next(iter(set(G[v]) & sides[1]))) for v in A)
            s.add_clause([-lit for lit in m])
    return None

def cyclic5(G):
    # Every cyclic shore contains a three-vertex path. Conversely, in a
    # connected cubic shore with boundary <=4, any tree has <=2 vertices.
    paths = sorted({tuple(sorted((u,v,w))) for v in G for u,w in combinations(G[v],2)})
    adj = [[] for _ in G]
    for i,(u,v) in enumerate(G.edges()):
        adj[u].append((v,2*i)); adj[v].append((u,2*i+1))
    for S,T in combinations(paths,2):
        A,B = set(S),set(T)
        if A&B:
            continue
        cap = bytearray([1])*(2*G.number_of_edges())
        for _ in range(5):
            par = {v:None for v in S}
            q = deque(S)
            dest = None
            while q and dest is None:
                v = q.popleft()
                for w,i in adj[v]:
                    if cap[i] and w not in par:
                        par[w] = v,i
                        if w in B:
                            dest = w
                            break
                        q.append(w)
            if dest is None:
                return False
            while dest not in A:
                v,i = par[dest]
                cap[i] -= 1; cap[i^1] += 1
                dest = v
    return True

def not_tait_colorable(G):
    edge = {frozenset(e):i for i,e in enumerate(G.edges())}
    with Minisat22() as s:
        for i in edge.values():
            x = [3*i+c+1 for c in range(3)]
            s.add_clause(x)
            for a,b in combinations(x,2):
                s.add_clause([-a,-b])
        for v in G:
            for a,b in combinations((edge[frozenset((v,w))] for w in G[v]),2):
                for c in range(1,4):
                    s.add_clause([-(3*a+c),-(3*b+c)])
        return not s.solve()

P = nx.petersen_graph()
N = pole(P,0,1,2)
twists = list(product(range(2),repeat=3))
seeds22 = []
for t in twists:
    H = assemble([N]*3,t)
    if not any(nx.is_isomorphic(H,K) for K in seeds22):
        seeds22.append(H)
print("Distinct intermediate 22-vertex graphs:",len(seeds22),flush=True)

def find():
    counts = Counter()
    for k,H in enumerate(seeds22):
        for v in H:
            for u,w in combinations(sorted(H[v]),2):
                T = pole(H,u,v,w)
                for t in twists:
                    G = assemble([N,N,T],t)
                    counts["examined"] += 1
                    pi = ring_permutation(G)
                    if pi is None:
                        continue
                    counts["two_rings"] += 1
                    if cyclic5(G) and not_tait_colorable(G):
                        print("Verified 34-vertex cyclically 5-edge-connected permutation snark:",
                              pi, "construction:",(k,u,v,w,t),flush=True)
                        return counts
    return counts

print("Seed recovery counts:",dict(find()))
```
