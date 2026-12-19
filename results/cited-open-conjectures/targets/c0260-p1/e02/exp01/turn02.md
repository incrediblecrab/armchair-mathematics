```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose3

def edge(u, v):
    return min(u, v), max(u, v)

def edge_list(G):
    return sorted(edge(u, v) for u, v in G.edges())

P = nx.Graph()
for i in range(5):
    P.add_edges_from([(i, (i+1)%5), (i, i+5), (i+5, 5+(i+2)%5)])

def blanusa(second):
    G = P.copy()
    G.remove_edges_from([(0,1), second])
    G.add_edges_from((10+u, 10+v) for u,v in P.edges() if min(u,v) >= 2)
    G.add_edges_from(zip((0,1,*second), (14,15,12,16)))
    return G

def flower(n):
    G = nx.Graph()
    for i in range(n):
        a,b,c,d = range(4*i, 4*i+4)
        j = 4*((i+1)%n)
        G.add_edges_from([(a,b),(a,c),(a,d),(b,j+1),
                          (c,j+(2 if i+1<n else 3)),(d,j+(3 if i+1<n else 2))])
    return G

def core(G, cut):
    H = G.copy()
    if len(cut) == 2:
        H.remove_edges_from(cut)
        return H, cut[0]+cut[1]
    u,v = cut[0]
    ports = tuple(sorted(set(G[u])-{v}) + sorted(set(G[v])-{u}))
    H.remove_nodes_from([u,v])
    return H, ports

def check(G, C):
    assert set(C) == set(edge_list(G))
    assert set(C.values()) <= set(range(6))
    for c in range(6):
        F = {e for e in C if C[e] == c}
        U = {v for e in F for v in e}
        assert len(U) == 2*len(F)
        if c >= 2:
            assert set(edge_list(G.subgraph(U))) == F

# Test the SAME gluing criterion for a single reusable record, this time
# on every labeled cut independently, without using any automorphisms.
# Stub i is 0; its port must have internal colors {1,2+i}.
def template(H, ports):
    E = edge_list(H)
    idx = {e:i for i,e in enumerate(E)}
    def x(e,c):
        return 6*idx[e]+1+c
    L = nx.line_graph(H)
    L = nx.relabel_nodes(L, {e:edge(*e) for e in L})
    A = []
    for e in E:
        A.append([x(e,c) for c in range(6)])
        A.extend([-x(e,c),-x(e,d)] for c,d in combinations(range(6),2))
        for f,d in nx.single_source_shortest_path_length(L,e,cutoff=2).items():
            if e < f:
                A.extend([-x(e,c),-x(f,c)] for c in range(0 if d==1 else 2,6))
    for i,v in enumerate(ports):
        assert H.degree(v) == 2
        for c in (1,2+i):
            A.append([x(edge(v,w),c) for w in H[v]])
    with Glucose3(bootstrap_with=A) as s:
        if not s.solve():
            return None
        m = set(s.get_model())
    C = {e:next(c for c in range(6) if x(e,c) in m) for e in E}
    T, D = H.copy(), C.copy()
    for i,v in enumerate(ports):
        assert {C[edge(v,w)] for w in H[v]} == {1,2+i}
        stub = edge(v,max(H)+1+i)
        T.add_edge(*stub)
        D[stub] = 0
    check(T,D)
    return C

tot = Counter()
samples = {}
for name,G in [('P',P),('Ba',blanusa((2,3))),('Bb',blanusa((3,8))),
               ('J5',flower(5)),('J7',flower(7))]:
    assert nx.is_connected(G) and all(d==3 for _,d in G.degree())
    E = edge_list(G)
    for side,cuts in [('L',[(e,f) for e,f in combinations(E,2) if len(set(e+f))==4]),
                      ('R',[(e,) for e in E if len((set(G[e[0]])|set(G[e[1]]))-set(e))==4])]:
        failures = []
        for cut in cuts:
            H,p = core(G,cut)
            C = template(H,p)
            if C is None:
                failures.append(cut)
            elif name=='P' and cut in [((0,1),(3,8)),((0,1),)]:
                samples[side] = H,p,C
        good = len(cuts)-len(failures)
        tot[side] += good
        print(name,side,"common record verified",good,"of",len(cuts),
              "first missing:",failures[:2],flush=True)

print("Labeled assemblies certified by this single record:", 24*tot['L']*tot['R'])
if len(samples)==2:
    H,p,C = samples['L']
    K,q,D = samples['R']
    off = 10
    for pi in __import__('itertools').permutations(range(4)):
        # At right port pi[i], relabel its strong color to the cyclic
        # successor of the strong color at left port i.
        perm = {2+pi[i]:2+(i+1)%4 for i in range(4)}
        G = nx.compose(H,nx.relabel_nodes(K,{v:off+v for v in K}))
        coloring = dict(C)
        coloring.update({edge(off+u,off+v):perm.get(c,c) for (u,v),c in D.items()})
        for i in range(4):
            e = edge(p[i],off+q[pi[i]])
            G.add_edge(*e)
            coloring[e] = 0
        check(G,coloring)
    print("Petersen sample core color strings in sorted edge order:",
          ''.join(str(C[e]) for e in edge_list(H)), ''.join(str(D[e]) for e in edge_list(K)))
    print("All 24 gluings of these same two strings checked on the assembled graph.")
```
