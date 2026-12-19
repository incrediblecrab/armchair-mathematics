```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod
import networkx as nx
from pysat.solvers import Minisat22

def edge(u, v):
    return (min(u, v), max(u, v))

def edges(G):
    return sorted(edge(u, v) for u, v in G.edges())

def petersen():
    G = nx.Graph()
    for i in range(5):
        G.add_edges_from([(i, (i+1)%5), (i, i+5), (i+5, 5+(i+2)%5)])
    return G

def flower(n):
    G = nx.Graph()
    for i in range(n):
        a,b,c,d = range(4*i, 4*i+4)
        j = 4*((i+1)%n)
        G.add_edges_from([(a,b),(a,c),(a,d),(b,j+1)])
        G.add_edges_from([(c,j+2),(d,j+3)] if i+1<n else [(c,j+3),(d,j+2)])
    return G

def cut_orbits(G):
    aut = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    E = edges(G)
    raw = [(e,f) for e,f in combinations(E,2) if len(set(e+f))==4]
    right = [(e,) for e in E if len((set(G[e[0]])|set(G[e[1]]))-set(e))==4]
    def reps(items):
        unseen = set(items)
        out = []
        while unseen:
            x = min(unseen)
            orbit = {tuple(sorted(edge(a[u],a[v]) for u,v in x)) for a in aut}
            assert orbit <= unseen
            unseen.difference_update(orbit)
            out.append((x,len(orbit)))
        assert sum(w for _,w in out)==len(items)
        return out
    return reps(raw), reps(right), len(aut)

def fragment(G, cut):
    H = G.copy()
    if len(cut)==2:
        ports = cut[0]+cut[1]
        H.remove_edges_from(cut)
    else:
        u,v = cut[0]
        ports = tuple(sorted(set(G[u])-{v})+sorted(set(G[v])-{u}))
        H.remove_nodes_from([u,v])
    assert len(set(ports))==4 and all(H.degree(x)==2 for x in ports)
    return H,ports

per4 = list(permutations(range(4)))
palette = list(permutations(range(2,6)))

def assemble(H,p,K,q,pi):
    off = max(H)+1
    J = nx.compose(H,nx.relabel_nodes(K,{v:off+v for v in K}))
    joins = [edge(p[i],off+q[pi[i]]) for i in range(4)]
    J.add_edges_from(joins)
    assert nx.is_connected(J) and all(d==3 for _,d in J.degree())
    return J,joins,off

def encoding(G, k, ordinary):
    E = edges(G)
    I = {e:i for i,e in enumerate(E)}
    def x(e,c):
        return 1+k*I[e]+c
    A = []
    for e in E:
        A.append([x(e,c) for c in range(k)])
        A.extend([-x(e,c),-x(e,d)] for c,d in combinations(range(k),2))
    for e,f in combinations(E,2):
        hit = not set(e).isdisjoint(f)
        if hit or any(G.has_edge(u,v) for u in e for v in f):
            A.extend([-x(e,c),-x(f,c)] for c in range(0 if hit else ordinary,k))
    return E,x,A

def verify(G,C):
    assert set(C)==set(edges(G)) and all(c in range(6) for c in C.values())
    for c in range(6):
        F = {e for e in C if C[e]==c}
        U = {v for e in F for v in e}
        assert len(U)==2*len(F)
        if c>=2:
            assert set(edges(G.subgraph(U)))==F

P = petersen()
PL,PR,_ = cut_orbits(P)
bl = []
for (l,_),(r,_) in product(PL,PR):
    H,p = fragment(P,l)
    K,q = fragment(P,r)
    for pi in per4:
        J,_,_ = assemble(H,p,K,q,pi)
        if any(nx.is_isomorphic(J,B) for B,_ in bl):
            continue
        _,_,A = encoding(J,3,3)
        with Minisat22(bootstrap_with=A) as s:
            if s.solve():
                continue
        B = nx.convert_node_labels_to_integers(J,ordering="sorted")
        bl.append((B,(l,r,pi)))
print("Nonisomorphic non-3-edge-colorable Petersen products, seeds:",[seed for _,seed in bl],flush=True)
assert len(bl)==2
bases = {"P":P,"Ba":bl[0][0],"Bb":bl[1][0],"J5":flower(5),"J7":flower(7)}

# A sufficient subfamily of records: all four stubs are ordinary 0;
# at each port the two other colors are ordinary 1 and one strong color.
# Enumerate its entire projection modulo permutations of the strong palette.
def records(H,ports):
    T = H.copy()
    leaf = max(T)+1
    stubs = [edge(v,leaf+i) for i,v in enumerate(ports)]
    T.add_edges_from(stubs)
    E,x,A = encoding(T,6,2)
    def y(i,c):
        return 6*len(E)+1+4*i+c-2
    for i,v in enumerate(ports):
        inner = [edge(v,w) for w in H[v]]
        A.extend([[x(stubs[i],0)],[x(e,1) for e in inner]])
        for c in range(2,6):
            xs = [x(e,c) for e in inner]
            A.append([-y(i,c),*xs])
            A.extend([-z,y(i,c)] for z in xs)
            if c>2:
                A.append([-y(i,c),*(y(j,c-1) for j in range(i))])
    out = {}
    with Minisat22(bootstrap_with=A) as s:
        while s.solve():
            m = {v for v in s.get_model() if v>0}
            t = tuple(next(c for c in range(2,6) if y(i,c) in m) for i in range(4))
            C = {e:next(c for c in range(6) if x(e,c) in m) for e in E}
            verify(T,C)
            for i,v in enumerate(ports):
                assert C[stubs[i]]==0 and {C[edge(v,w)] for w in H[v]}=={1,t[i]}
            assert t not in out
            out[t] = {e:C[e] for e in edges(H)}
            s.add_clause([-y(i,c) for i,c in enumerate(t)])
    return out

L,R = [],[]
for name,G in bases.items():
    lc,rc,na = cut_orbits(G)
    print(name,"automorphisms",na,"cut orbits",len(lc),len(rc),"raw cuts",
          sum(w for _,w in lc),sum(w for _,w in rc),flush=True)
    for cuts,store,side in [(lc,L,"L"),(rc,R,"R")]:
        hist = Counter()
        for cut,w in cuts:
            H,p = fragment(G,cut)
            D = records(H,p)
            store.append((name,cut,w,H,p,D,tuple(sorted(D))))
            hist[len(D)]+=1
        print(name,side,"#canonical records -> #cut orbits",sorted(hist.items()),flush=True)

def canon(t):
    d = {}
    return tuple(d.setdefault(c,2+len(d)) for c in t)

@lru_cache(None)
def rotated(Q,pi):
    return tuple(sorted(canon(tuple(q[i] for i in pi)) for q in Q))

@lru_cache(None)
def compatible(p,q):
    # All relative palette permutations fixing the common stub color;
    # remove duplicate records caused by unused colors.
    images = {tuple(z[c-2] for c in q) for z in palette}
    return sum(all(a!=b for a,b in zip(p,r)) for r in images)

@lru_cache(None)
def score(Ps,Qs):
    return sum(compatible(p,q) for p in Ps for q in Qs)

hist = Counter()
raw = covered_raw = 0
worst = None
zeros = []
for a,b in product(L,R):
    w = a[2]*b[2]
    for pi in per4:
        n = score(a[-1],rotated(b[-1],pi))
        hist[n]+=1
        raw+=w
        if n:
            covered_raw+=w
            if worst is None or n<worst[0]:
                worst=(n,a,b,pi)
        elif len(zeros)<6:
            zeros.append((a[:2],b[:2],pi))
print("Assemblies (cut-orbit representatives x 24; raw labeled construction choices):",
      sum(hist.values()),raw)
print("Covered by restricted projections:",sum(hist.values())-hist[0],covered_raw,
      "uncovered examples:",zeros)
print("Compatibility score range:",min(hist),max(hist),"lowest five bins:",sorted(hist.items())[:5])

if worst:
    n,a,b,pi = worst
    J,joins,off = assemble(a[3],a[4],b[3],b[4],pi)
    p,q,z = next((p,q,z) for p,q,z in product(a[5],b[5],palette)
                 if all(p[i]!=z[q[pi[i]]-2] for i in range(4)))
    C = dict(a[5][p])
    C.update({edge(u+off,v+off):(z[c-2] if c>=2 else c)
              for (u,v),c in b[5][q].items()})
    C.update(dict.fromkeys(joins,0))
    verify(J,C)
    print("Least positive score witness:",n,a[:2],b[:2],pi,"port records",p,q,"relative palette",z)
    print("Edges:",edges(J))
    print("Colors in edge order:","".join(str(C[e]) for e in edges(J)))
```
