```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
import base64, zlib
import networkx as nx
from pysat.solvers import Solver

def g6(G):
    return nx.to_graph6_bytes(G, header=False).strip().decode()

def unique(graphs):
    buckets = defaultdict(list)
    for G in graphs:
        key = tuple(sorted(tuple(sorted(Counter(ds.values()).items()))
                           for _, ds in nx.all_pairs_shortest_path_length(G)))
        B = buckets[key]
        if not any(nx.is_isomorphic(G, H) for H in B):
            B.append(G)
    return [G for B in buckets.values() for G in B]

def port(G):
    p, = [v for v, d in G.degree() if d == 2]
    return p

def join(A, B):
    G = nx.disjoint_union(A, B)
    p, q = [v for v, d in G.degree() if d == 2]
    G.add_edge(p, q)
    return G

def subdiv(G, edge, p):
    a, b = edge
    G.remove_edge(a, b)
    G.add_edges_from(((a, p), (b, p)))

def poles(n, cub, pol):
    for G in cub.get(n-1, []):
        for e in G.edges():
            H = G.copy()
            subdiv(H, e, n-1)
            yield H
    for A in pol.get(n-2, []):
        p = port(A)
        a, b = A[p]
        H = A.copy()
        H.remove_edge(p, a)
        H.add_edges_from(((a, n-2), (n-2, n-1), (n-1, p), (p, n-2)))
        yield H
    for A in pol.get(n-4, []):
        H = A.copy()
        r = port(A)
        x, a, b, p = range(n-4, n)
        H.add_edges_from(((r,x),(x,a),(x,b),(a,b),(a,p),(b,p)))
        yield H

def cubics(n, cub, pol):
    for A in cub[n-2]:
        for e, f in combinations(A.edges(), 2):
            H = A.copy()
            subdiv(H, e, n-2)
            subdiv(H, f, n-1)
            H.add_edge(n-2, n-1)
            yield H
    for A in cub.get(n-4, []):
        for u, v in A.edges():
            H = A.copy()
            H.remove_edge(u, v)
            p, a, b, q = range(n-4, n)
            H.add_edges_from(((u,p),(p,a),(p,b),(a,b),(q,a),(q,b),(q,v)))
            yield H
    for t in range(5, n//2 + 1, 2):
        for A in pol[t]:
            for B in pol[n-t]:
                yield join(A, B)

def colour(G, k=4):
    def x(v,i): return 1 + k*v + i
    C = []
    for v in G:
        C.append([x(v,i) for i in range(k)])
        C.extend([-x(v,i),-x(v,j)] for i,j in combinations(range(k),2))
        a,b,d = G[v]
        C.extend([-x(a,i),-x(b,i),-x(d,i)] for i in range(k))
        C.extend([-x(a,i),-x(b,j),-x(d,h)] for i,j,h in permutations(range(k),3))
    for u,v in G.edges():
        C.extend([-x(u,i),-x(v,i)] for i in range(k))
    C += [[x(0,0)],[x(min(G[0]),1)]]
    with Solver(name='g3', bootstrap_with=C) as S:
        if not S.solve(): return None
        M = set(S.get_model())
    c = [next(i for i in range(k) if x(v,i) in M) for v in range(len(G))]
    assert all(c[u]!=c[v] for u,v in G.edges())
    assert all(len({c[w] for w in G[v]})==2 for v in G)
    return c

def free(G):
    n = len(G)
    E = {p:i for i,p in enumerate(combinations(range(n),2), 1)}
    def e(u,v): return E[min(u,v),max(u,v)]
    C = [[-e(u,v)] for u,v in G.edges()]
    for a,b,c in combinations(range(n),3):
        p,q,r = e(a,b),e(b,c),e(a,c)
        C.extend(([-p,-q,r],[-p,-r,q],[-q,-r,p]))
    for v in G:
        a,b,c = G[v]
        p,q,r = e(a,b),e(b,c),e(a,c)
        C.extend(([p,q,r],[-p,-q],[-p,-r],[-q,-r]))
    with Solver(name='g3', bootstrap_with=C) as S:
        if not S.solve(): return None
        M = set(S.get_model())
    c = [min([v]+[u for u in range(v) if e(u,v) in M]) for v in range(n)]
    assert all(c[u]!=c[v] for u,v in G.edges())
    assert all(len({c[w] for w in G[v]})==2 for v in G)
    return c

F = nx.from_graph6_bytes(b'FFqbG')
def hasF(G):
    for u,v in list(nx.bridges(G)):
        G.remove_edge(u,v)
        sides = list(nx.connected_components(G))
        G.add_edge(u,v)
        if any(len(side)==7 and nx.is_isomorphic(G.subgraph(side),F) for side in sides):
            return True
    return False

cub, pol = {4:[nx.complete_graph(4)]}, {}
for n in range(5,12):
    if n%2: pol[n] = unique(poles(n,cub,pol))
    else: cub[n] = unique(cubics(n,cub,pol))
print("Cubic counts:", {n:len(L) for n,L in cub.items()})
print("One-port counts:", {n:len(L) for n,L in pol.items()})
assert [len(cub[n]) for n in (4,6,8,10)] == [1,2,5,19]

fseeds = unique(join(F,A) for L in pol.values() for A in L)
assert len(fseeds)==138
assert all(hasF(G) for G in fseeds)
print("F-containing rejected bases:", sorted(Counter(map(len,fseeds)).items()))
packed = '\n'.join(sorted(g6(G) for G in fseeds)).encode()
print("F base list (zlib, base85):", base64.b85encode(zlib.compress(packed,9)).decode())

R10 = [G for G in cub[10] if colour(G) is None]
assert len(R10)==3 and all(free(G) is None for G in R10)
print("Three order-10 rejected bases:", [g6(G) for G in R10])
for n in (12,14,16):
    bridges = unique(join(A,B) for t in range(5,n//2+1,2)
                     for A in pol[t] for B in pol[n-t])
    other = [g6(G) for G in bridges if not hasF(G) and colour(G) is None]
    print("Bridged bases of order", n, "tested:", len(bridges),
          "non-F four-rejections:", other)

for G in R10:
    G = nx.from_graph6_bytes(g6(G).encode())
    uf = nx.utils.UnionFind(G)
    T,D = [],[]
    for u,v in sorted(tuple(sorted(e)) for e in G.edges()):
        if uf[u]==uf[v]:
            D.append((u,v))
        else:
            T.append((u,v))
            uf.union(u,v)
    count = Counter()
    for m in range(1,1<<len(D)):
        H = nx.Graph()
        H.add_nodes_from(range(20))
        for (u,v), s in [(e,0) for e in T]+[(e,m>>i&1) for i,e in enumerate(D)]:
            H.add_edges_from(((2*u,2*v+s),(2*u+1,2*v+1-s)))
        assert nx.is_connected(H) and all(d==3 for _,d in H.degree())
        if hasF(H):
            count['F'] += 1
        elif colour(H) is not None:
            count['four'] += 1
        else:
            c = free(H)
            count['unrestricted UNSAT' if c is None else 'HIT'] += 1
            print("Four-reject",g6(G),D,m,"upper witness:",c)
    print("Order-20 covers of",g6(G),"ordered chords",D,"counts",dict(count))
```
