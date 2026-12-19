```python
from itertools import combinations, permutations
from collections import Counter, defaultdict, deque
import networkx as nx
from pysat.solvers import Solver

# Complete the missing overlap type. If two distinct seed cores touch,
# both must be triangles and each is a satellite of the other. The
# joining edge is unique because satellites of one seed are disjoint.
# Each core has two remaining satellites. The only possible overlaps
# among these are whole triangles or diamonds, in a partial matching.
def reciprocal(r, diamonds):
    G = nx.Graph()
    G.add_edges_from([(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3)])
    for i in range(r):
        a = len(G)
        if i < diamonds:
            G.add_edges_from((a+x,a+y) for x,y in
                             [(0,2),(0,3),(1,2),(1,3),(2,3)])
        else:
            G.add_edges_from([(a,a+1),(a+1,a+2),(a+2,a)])
        G.add_edges_from([(1+i,a),(4+i,a+1)])
    for i in list(range(1+r,3))+list(range(4+r,6)):
        a = len(G)
        G.add_edges_from([(i,a),(a,a+1),(a+1,a+2),(a+2,a)])
    return G

def completions(G, free):
    if not free:
        yield G.copy()
        return
    u,*tail = free
    yield from completions(G,tail)
    for i,v in enumerate(tail):
        if G.has_edge(u,v):
            continue
        G.add_edge(u,v)
        yield from completions(G,tail[:i]+tail[i+1:])
        G.remove_edge(u,v)

def audit(G):
    n=len(G); V=set(G)
    assert nx.is_connected(G) and max(dict(G.degree()).values())==3
    tri={frozenset((i,j,k)) for i in G for j in G[i] for k in set(G[i])&set(G[j])}
    assert set.union(set(),*tri)==V  # so a seed cannot have a triangle-free long core
    H=nx.Graph()
    for T in tri: H.add_edges_from(combinations(T,2))
    bag={u:i for i,B in enumerate(nx.connected_components(H)) for u in B}
    seeds=[]; cores=[]; aim={}
    for T in sorted(tri,key=sorted):
        regions=[]; ports={}
        for u in sorted(T):
            z=set(G[u])-T
            if len(z)!=1: break
            v=z.pop(); U=frozenset({v}|(set(G[v])-{u}))
            if U not in tri or U&T or any(U&W for W in regions): break
            regions.append(U); ports[u]=bag[v]
        else:
            cores.append(T); seeds.append(frozenset.union(T,*regions)); aim.update(ports)
    assert len(cores)>=2 and sum(map(len,cores))==len(aim)
    assert len(cores)==len(set(cores))
    ds=dict(nx.all_pairs_shortest_path_length(G,cutoff=3))
    pairs=[(u,v,d) for u in G for v,d in ds[u].items() if u<v]
    # Check the stronger transversal lemma: three DISJOINT 3-packings,
    # each hitting every actual seed, with no claim that any extends.
    sel=[]
    for T in cores:
        if not any(set(G[u])&U for u in T for U in sel): sel.append(T)
    use=[set(),set(),set()]; pack=[set(),set(),set()]
    assert all(len({aim[u] for u in T})==3 for T in sel)
    assert max(Counter(aim[u] for T in sel for u in T).values())<=3
    def decompose(j):
        if j==len(sel): return True
        for p in permutations(sorted(sel[j])):
            if any(aim[u] in use[c] for c,u in enumerate(p)): continue
            for c,u in enumerate(p):
                use[c].add(aim[u]); pack[c].add(u)
            if decompose(j+1): return True
            for c,u in enumerate(p):
                use[c].remove(aim[u]); pack[c].remove(u)
        return False
    assert decompose(0)
    assert sum(map(len,pack))==len(set.union(*pack))
    for D in pack:
        assert all(D&S for S in seeds)
        assert not any(u in D and v in D for u,v,d in pairs)

    x=lambda i,c:3*i+c+1
    on=lambda i:3*n+i+1
    F=[[-on(i),x(i,0),x(i,1),x(i,2)] for i in G]
    for i,j,d in pairs:
        F.extend([-x(i,c),-x(j,c)] for c,h in enumerate((1,1,2)) if d<=h)
    bans=[[-i-1,-j-1] for i,j,d in pairs]
    cuts=[tuple(sorted(S)) for S in seeds]
    with Solver(name='g4',bootstrap_with=F) as A:
        assert all(not A.solve(assumptions=[on(i) for i in S]) for S in cuts)
        hit=None
        for k in range(n+1):
            for D in combinations(range(n),k):
                if any(v in ds[u] for u,v in combinations(D,2)): continue
                if any(set(D).isdisjoint(S) for S in cuts): continue
                if hit is None: hit=k
                if A.solve(assumptions=[on(i) for i in range(n) if i not in D]):
                    M=set(A.get_model())
                    w=''.join('D' if i in D else next('ABC'[c] for c in range(3)
                                                     if x(i,c) in M) for i in range(n))
                    assert all(w[u]!=w[v] or d>(1,1,2,3)['ABCD'.index(w[u])]
                               for u,v,d in pairs)
                    return len(cores),len(set(seeds)),hit,k,w,[sorted(X) for X in pack]
                S=tuple(sorted(a-on(0) for a in A.get_core()))
                assert S and set(D).isdisjoint(S)
                cuts.append(S)
        assert all(not A.solve(assumptions=[on(i) for i in S]) for S in cuts)
    with Solver(name='g4',bootstrap_with=bans+[[i+1 for i in S] for S in cuts]) as H:
        assert not H.solve()
    print("COUNTEREXAMPLE edges",sorted(G.edges()),"ABC-uncolourable subsets",cuts,flush=True)
    raise SystemExit

# Canonicalize by exact uncoloured-graph isomorphism, ignoring which cores
# were designated in the construction. The hash is only a bucket filter.
buckets=defaultdict(list); hist=Counter(); mult=Counter(); flags=Counter(); ex=None
for r in range(3):
    for diamonds in range(r+1):
        G=reciprocal(r,diamonds); raw=0; new=0
        for H in completions(G,sorted(u for u,d in G.degree() if d==2)):
            raw+=1
            key=(len(H),H.number_of_edges(),nx.weisfeiler_lehman_graph_hash(H))
            if any(nx.is_isomorphic(H,J) for J in buckets[key]): continue
            buckets[key].append(H); new+=1
            c,s,h,k,w,pack=audit(H)
            hist[h,k]+=1; mult[c,s]+=1; flags[len(H),k]+=1
            if ex is None or (k-h,k,c)>ex[0]:
                H0=nx.Graph(); H0.add_nodes_from(range(len(H))); H0.add_edges_from(H.edges())
                ex=((k-h,k,c),nx.to_graph6_bytes(H0,header=False).strip().decode(),w,pack)
        print("reciprocal pair: shared satellites",r,"diamonds",diamonds,
              "labelled partial matchings",raw,"new unlabelled hosts",new,flush=True)
print("all reciprocal pairs, exact host count",sum(hist.values()),
      "(minimum all-seed transversal, minimum D)",sorted(hist.items()),
      "(seed cores,distinct regions)",sorted(mult.items()),
      "(order,minimum D)",sorted(flags.items()),
      "max gap (score,graph6,colouring,three disjoint transversals)",ex,flush=True)
```
