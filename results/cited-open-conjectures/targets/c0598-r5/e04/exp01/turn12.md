```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import networkx as nx
import numpy as np

# Can every seed be completed so that even TWO UNRESTRICTED mobile cops
# lose to a robber confined to K, not just so that c(K)=3?
pairs = list(combinations(range(6), 2))
core = nx.Graph()
core.add_nodes_from(range(15))
core.add_edges_from((i,j) for i,j in combinations(range(15),2)
                    if set(pairs[i]).isdisjoint(pairs[j]))
S = {i for i,q in enumerate(pairs) if 0 in q}
D = set(core)-S

def pathsets(G,k):
    total = 0
    def dfs(v, left, depth):
        if depth == k:
            return 1
        adj = set(G[v])
        return sum(dfs(z,left-adj,depth+1) for z in left & adj)
    total = sum(dfs(v,set(G)-{v},1) for v in G)
    assert total % 2 == 0
    return total//2

def game(G,d,region=None):
    V = sorted(G)
    n = len(V)
    assert n <= 32
    R = set(V) if region is None else set(region)
    nb = [[j for j,y in enumerate(V) if x==y or G.has_edge(x,y)] for x in V]
    N = np.array([sum(1<<j for j in L) for L in nb],dtype=np.uint32)
    T = np.full((n,)*d,sum(1<<i for i,v in enumerate(V) if v in R),dtype=np.uint32)
    for i in range(d):
        sh = [1]*d
        sh[i] = n
        T &= ~N.reshape(sh)
    reps = tuple(np.array(i) for i in zip(*combinations_with_replacement(range(n),d)))
    history = []
    while True:
        t = T[reps]
        history.append((sum(int(s).bit_count() for s in t),int(np.count_nonzero(t))))
        E = np.zeros_like(T)
        for j in range(n):
            if V[j] in R:
                E |= ((T >> j) & 1)*N[j]
        for i in range(d):
            slab = np.moveaxis(E,i,0)
            E = np.moveaxis(np.stack([np.bitwise_and.reduce(slab[L],axis=0) for L in nb]),0,i)
        E &= T
        if np.array_equal(T,E):
            return history
        T = E

H = core.copy()
H.add_edges_from((15,x) for x in S)
print("core+w, two mobile cops allowed everywhere; robber restricted to core:",
      game(H,2,core))
H.add_edge(15,16)
print("core+w+pendant, path-set counts (5,6):",[pathsets(H,k) for k in (5,6)])
q = pairs.index((0,1))
I = D - set(core[q])
assert not core.subgraph(I).number_of_edges()
print("after guarding S and parking on symbol pair 01, residual:",[pairs[i] for i in sorted(I)])
covers = [D & ({i,j}|set(core[i])|set(core[j])) for i,j in combinations_with_replacement(core,2)]
print("two core cops: maximum number of the ten vertices of D dominated:",max(map(len,covers)))

# For any seed, attach a copy of the core with S complete to ALL
# nonzero old vertices, and with no other core--old edges. If both old
# and core occur in an induced P6, check all type words for the only
# case that cannot be projected directly onto H: >=2 nonzero old vertices.
# In this test, even the old neighborhood of 0 is left unspecified.
def forced(a,b):
    if (a in "0R") != (b in "0R"):
        return {a,b}=={"R","S"}
    return None

mixed = []
for word in product("0RSD",repeat=6):
    if word.count("0")>1 or word.count("R")<2 or not set(word)&set("SD"):
        continue
    if all((e:=forced(word[i],word[j])) is None or e==(j-i==1)
           for i,j in combinations(range(6),2)):
        mixed.append("".join(word))
print("unprojectable mixed induced-P6 type words:",mixed)
assert not mixed

def graft(old):
    n = len(old)
    assert set(old)==set(range(n))
    G = nx.compose(old,nx.relabel_nodes(core,lambda v:v+n))
    G.add_edges_from((i,n+j) for i in old if i for j in S)
    return G,n

def hole(H,k):
    for W in combinations(sorted(H),k):
        if all(sum(y in H[x] for y in W)==2 for x in W) and nx.is_connected(H.subgraph(W)):
            return W

def check(name,G,n,marked):
    J = set(range(n,n+15))
    R = set(G)-{0}-set(G[0])
    K = next(C for C in nx.connected_components(G.subgraph(R)) if J<=C)
    assert set(marked)<=K
    assert all(G.has_edge(x,y)==(j==i+1) for i,x in enumerate(marked)
               for j,y in enumerate(marked) if j>i)
    assert nx.is_connected(G)
    print(name,"G (n,m,P5,P6):",len(G),len(G.edges),pathsets(G,5),pathsets(G,6))
    print("K (n,m,diam,P5,P6):",len(K),len(G.subgraph(K).edges),nx.diameter(G.subgraph(K)),
          pathsets(G.subgraph(K),5),pathsets(G.subgraph(K),6))
    hist=Counter()
    for u in G:
        Y=G.subgraph(K-{u}-set(G[u]))
        k=next((k for k in (4,5,6) if hole(Y,k)),None)
        assert k
        hist[k]+=1
    allowed=K-{3,marked[2]}-set(G[3])-set(G[marked[2]])
    shared=next(W for k in (4,5,6) if (W:=hole(G.subgraph(allowed),k)))
    print("all-guard shortest residual holes:",sorted(hist.items()),
          "shared hole for 3 and midpoint:",shared)
    closed={v:set(G[v])|{v} for v in G}
    h=[sum(set.union(*(closed[v] for v in P))==set(G) for P in combinations(G,k))
       for k in (2,3,4)]
    print("dominating sets at sizes 2,3,4:",h)
    for label,B,d,reg in [("G, robber only in core",G,2,J),("K",G.subgraph(K),2,None),
                           ("K",G.subgraph(K),3,None),("G",G,2,None),("G",G,3,None)]:
        print(label,d,"(safe states, nonempty unordered openings):",game(B,d,reg))

old=nx.cycle_graph(6)
marked=[2,6,7,8,4]
nx.add_path(old,marked)
old.add_edges_from([(6,5),(8,1)])
G,n=graft(old)
check("touching seed",G,n,marked)

# Preserve the strictly separate branch as well: K is the core itself;
# w is complete to the old cycle and adjacent to S, and there are no
# cycle--core edges. All cycle vertices project to w in the confined game.
G=nx.compose(nx.cycle_graph(6),nx.relabel_nodes(core,lambda v:v+7))
G.add_edges_from((6,i) for i in range(6))
G.add_edges_from((6,i+7) for i in S)
marked=[7+pairs.index(v) for v in [(0,1),(2,3),(0,4),(1,2),(0,3)]]
check("strictly separate mask-zero seed",G,7,marked)
```
