```python
from collections import Counter, deque
from itertools import combinations
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Follow an alpha-critical family with the smallest possible STRICT MISS:
# kW-(2k+1)A=-1. Then ask whether adding edges gives a new planar core
# whose unit weights cross the threshold. Only reject an entire family of
# augmentations when an exact independent set survives their union.
def expand(G, y, k):
    u,v = sorted(G[y])
    H = G.copy()
    H.remove_edges_from([(u,y),(v,y)])
    # Keep y as one of two twins; join the twins by a private odd path.
    s = max(H)+1
    path = [y]+list(range(s,s+2*k+1))
    z = path[-1]
    H.add_edges_from(zip(path,path[1:]))
    H.add_edges_from([(u,y),(v,y),(u,z),(v,z)])
    return H,path[1]

def alpha_solver(G):
    n = len(G)
    assert set(G)==set(range(n))
    edgeclauses = [[-u-1,-v-1] for u,v in G.edges()]
    def witness(b):
        enc = CardEnc.atleast(lits=list(range(1,n+1)),bound=b,top_id=n,
                              encoding=EncType.seqcounter)
        with Solver(name="g4",bootstrap_with=edgeclauses+enc.clauses) as sol:
            if sol.solve():
                I = frozenset(i-1 for i in sol.get_model() if 1<=i<=n)
                assert len(I)>=b and not any(u in I and v in I for u,v in G.edges())
                return I
    return witness

def dual_tau(G):
    ok,emb = nx.check_planarity(G)
    assert ok
    seen,face,T = set(),{},[]
    nf = 0
    for u in G:
        for v in G[u]:
            if (u,v) not in seen:
                f = emb.traverse_face(u,v,seen)
                for x,y in zip(f,f[1:]+f[:1]):
                    face[x,y] = nf
                if len(f)%2:
                    T.append(nf)
                nf += 1
    dual = nx.Graph()
    dual.add_nodes_from(range(nf))
    dual.add_edges_from((face[u,v],face[v,u]) for u,v in G.edges())
    K = nx.Graph()
    for p,u in enumerate(T):
        dist = nx.single_source_shortest_path_length(dual,u)
        for v in T[p+1:]:
            K.add_edge(u,v,weight=dist[v])
    matching = nx.min_weight_matching(K,weight="weight")
    assert len(matching)*2==len(T)
    return sum(K[u][v]["weight"] for u,v in matching)

def even_distances(G):
    D = nx.Graph()
    for u,v in G.edges():
        D.add_edges_from([((u,0),(v,1)),((u,1),(v,0))])
    return [nx.single_source_shortest_path_length(D,(u,0)) for u in range(len(G))]

def augment(G,k,A):
    distances = even_distances(G)
    og = min(ds[u,1] for u,ds in enumerate(distances))
    assert og==2*k+3
    # In any eligible augmentation each new edge by itself is planar and
    # its endpoints had no even path (even walk suffices here) of length
    # <2k+2. A shorter even walk together with the edge contains a short
    # odd cycle, since the base has no such cycle.
    possible = []
    H = G.copy()
    for u,v in combinations(range(len(G)),2):
        if H.has_edge(u,v) or distances[u][v,0]<2*k+2:
            continue
        H.add_edge(u,v)
        if nx.check_planarity(H)[0]:
            possible.append((u,v))
        H.remove_edge(u,v)
    H.add_edges_from(possible)
    I = alpha_solver(H)(A)
    return possible,I

def test(k,t,G,stats,open_examples):
    W,A = len(G),k*(t+1)+1
    assert W==(2*k+1)*(t+1)+2
    assert G.number_of_edges()==(2*k+3)*(t+1)
    f = alpha_solver(G)
    assert f(A) is not None and f(A+1) is None
    d = W-2*A
    assert dual_tau(G)==d==t+1 and k*W-(2*k+1)*A==-1
    edges,I = augment(G,k,A)
    stats[k,t,"profiles"] += 1
    stats[k,t,"admissible single edges"] += len(edges)
    stats[k,t,"protected even in union"] += int(I is not None)
    if I is None and len(open_examples)<8:
        open_examples.append((k,t,nx.to_graph6_bytes(G,header=False).decode().strip(),edges))

def unique(children):
    # WL is a bucket key only. Final deduplication is exact isomorphism.
    buckets = {}
    for G in children:
        key = nx.weisfeiler_lehman_graph_hash(G)
        b = buckets.setdefault(key,[])
        if not any(nx.is_isomorphic(G,H) for H in b):
            b.append(G)
    return [G for b in buckets.values() for G in b]

stats,opens = Counter(),[]
for k in (2,3,4):
    layer = [nx.cycle_graph(2*k+3)]
    for t in range(4):
        for G in layer:
            test(k,t,G,stats,opens)
        if t<3:
            layer = unique(expand(G,y,k)[0] for G in layer for y in G if G.degree(y)==2)
    # A reproducible deeper chain; it always expands the first private
    # vertex of the immediately preceding replacement.
    G,y = nx.cycle_graph(2*k+3),0
    for t in range(1,9):
        G,y = expand(G,y,k)
        if t in (4,6,8):
            test(k,t,G,stats,opens)
    for t in (0,1,2,3,4,6,8):
        print("k,t",k,t,"W,A",(2*k+1)*(t+1)+2,k*(t+1)+1,
              "base profiles",stats[k,t,"profiles"],
              "individually admissible extra edges",stats[k,t,"admissible single edges"],
              "profiles with an A-set surviving ALL such edges",
              stats[k,t,"protected even in union"],flush=True)
print("first unprotected instances (k,t,graph6,admissible extra edges):",opens)
```
