```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx

def occupancy(c, t):
    # Delete vertex 0. Its classmate is vertex 1; other classes are
    # interchangeable and their two vertices are interchangeable.
    for a0 in (0, 1):
        for a in combinations_with_replacement(range(3), c-1):
            if a0 + sum(a) == t:
                yield (a0,) + a

def minimize(c, a):
    n, mu = 2*c, c-1
    A = ({1} if a[0] else set()) | {
        2*i+j for i in range(1,c) for j in range(a[i])
    }
    B = set(range(1,n)) - A
    fixed, free = [], []
    for u,v in combinations(range(n), 2):
        if u//2 == v//2:
            continue
        if u in A and v in B:
            fixed.append((u,v))
        elif v in A and u in B:
            fixed.append((v,u))
        else:
            free.append((u,v))
    base = Counter(v for u,v in fixed)
    inc = Counter(v for e in free for v in e)
    net = nx.MultiDiGraph()
    sink = -1
    net.add_node(sink, demand=len(free))
    for j,(u,v) in enumerate(free,n):
        net.add_node(j,demand=-1)
        for w in (u,v):
            net.add_edge(j,w,key=0,capacity=1,weight=0)
    for v in range(n):
        for d in range(base[v],base[v]+inc[v]):
            net.add_edge(v,sink,key=d,capacity=1,weight=2*(d-mu)+1)
    cost,flow = nx.network_simplex(net)
    G = nx.DiGraph()
    G.add_nodes_from(range(n))
    G.add_edges_from(fixed)
    for j,(u,v) in enumerate(free,n):
        G.add_edge(*((v,u) if flow[j][u][0] else (u,v)))
    score = sum((d-mu)**2 for _,d in G.in_degree())
    assert score == cost + sum((base[v]-mu)**2 for v in range(n))
    assert all(G.in_degree(v)+G.out_degree(v)==2*mu for v in G)
    assert all(not G.has_edge(v,u) for u in A for v in B)
    strong = all(nx.is_strongly_connected(G.subgraph(side)) for side in (A,B))
    return score, strong, G, A

def replay(c, mask, rows, score):
    n=2*c
    G=nx.DiGraph()
    G.add_nodes_from(range(n))
    for u in range(n):
        for v in range(n):
            if rows[u] >> v & 1:
                G.add_edge(u,v)
    for u,v in combinations(range(n),2):
        assert int(G.has_edge(u,v))+int(G.has_edge(v,u))==int(u//2!=v//2)
    assert not any(G.has_edge(u,u) for u in G)
    assert sum((d-(c-1))**2 for _,d in G.out_degree())==score
    A={v for v in range(1,n) if mask>>v&1}
    B=set(range(1,n))-A
    assert nx.is_strongly_connected(G.subgraph(A))
    assert nx.is_strongly_connected(G.subgraph(B))
    assert not any(G.has_edge(v,u) for v in B for u in A)
    return True

for c in (5,6,7,9):
    print("c =",c,"| t: (occupancy patterns, global min with A->B, witness has both ends strong)")
    for t in (1,*range(3,c)):
        opts = [minimize(c,a) for a in occupancy(c,t)]
        score = min(z[0] for z in opts)
        witness = next((z for z in opts if z[0]==score and z[1]),None)
        print(t, (len(opts),score,bool(witness)))
        if witness and c==6:
            _,_,G,A = witness
            rows = tuple(sum(1<<v for v in G.successors(u)) for u in G)
            mask = sum(1<<v for v in A)
            assert replay(c,mask,rows,score)
            print("  deleted=0, A mask, adjacency rows (hex):",hex(mask),
                  " ".join(f"{r:03x}" for r in rows))
```
