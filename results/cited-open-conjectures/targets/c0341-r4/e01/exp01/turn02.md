```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np

# Finite core check for an all-k reduction. A zero edge parameter in a
# core identifies its endpoints, so include all iterated edge contractions.
def bipyramid(m):
    G = nx.cycle_graph(m)
    G.add_edges_from((h, i) for h in (m, m+1) for i in range(m))
    return G

def contractions(m):
    todo = [bipyramid(m)]
    seen = []
    while todo:
        G = nx.convert_node_labels_to_integers(todo.pop())
        if any(len(G) == len(H) and G.size() == H.size()
               and nx.is_isomorphic(G, H) for H in seen):
            continue
        seen.append(G)
        for u, v in G.edges:
            todo.append(nx.contracted_nodes(G, u, v, self_loops=False))
    return seen

def induced_cycles(G, E):
    for h in range(3, len(G)+1):
        for vs in combinations(G.nodes, h):
            H = G.subgraph(vs)
            if all(d == 2 for _, d in H.degree) and nx.is_connected(H):
                yield tuple(i for i, (u, v) in enumerate(E) if u in vs and v in vs)

def verify(G, k):
    n = len(G)
    E = list(G.edges)
    B, L = k+1, 2*k+3
    shape = (B,)*len(E)
    admiss = np.ones(shape, dtype=bool)
    # For fully paired edges, a chord splits a short odd closed walk
    # into two odd walks whose total length is the original length + L.
    for ix in induced_cycles(G, E):
        h = len(ix)
        x = tuple(2*(y+1) for y in np.ogrid[(slice(B),)*h])
        ok = np.ones((B,)*h, dtype=bool)
        for F in range(1, 1<<h):
            if F.bit_count()%2:
                ok &= sum(L-a if F>>j & 1 else a for j,a in enumerate(x)) >= L
        admiss &= ok.reshape(tuple(B if j in ix else 1 for j in range(len(E))))
    if n == 1:
        return 1, 0
    sets = [sum(1<<j for j in c) for c in combinations(range(2*k+1), k)]
    D = np.array([[k-(a&b).bit_count() for b in sets] for a in sets], dtype=np.int32)
    N = len(D)
    axes = list(np.ogrid[(slice(N),)*(n-2)]) if n>2 else []
    color = np.zeros(shape, dtype=bool)
    for h in range(B):
        ids = [0, int(np.flatnonzero(D[0] == h)[0]), *axes]
        enc = np.zeros((N,)*(n-2),dtype=np.int32)
        for u,v in E:
            enc *= B
            enc += D[ids[u],ids[v]]
        color.flat[enc.ravel()] = True
    for i in range(len(E)):
        a = color.swapaxes(0,i)
        a[:-1] |= a[1:].copy()
    bad = admiss & ~color
    if np.any(bad):
        idx = int(np.flatnonzero(bad)[0])
        print("UNRESOLVED",n,E,k,tuple(1+v for v in np.unravel_index(idx,shape)),flush=True)
    return int(np.count_nonzero(admiss)), int(np.count_nonzero(bad))

for m in (4,5):
    graphs = contractions(m)
    print("m",m,"contraction types by (vertices,edges)",
          sorted(Counter((len(g),g.size()) for g in graphs).items()),flush=True)
    G = bipyramid(m)
    cyc = list(induced_cycles(G,list(G.edges)))
    print("induced cycle counts",sorted(Counter(map(len,cyc)).items()),flush=True)
    for k in (1,2):
        data = [verify(H,k) for H in graphs if len(H)<len(G)]
        print("proper contractions: m,k,types,total admissible,unresolved",
              m,k,len(data),sum(a for a,b in data),sum(b for a,b in data),flush=True)

# Exact cut-peeling check used for the sole non-width-one facet type at m=5.
# In an L-layer cut decomposition an odd cycle facet F has slack
# (sum of disagreements with F - L)/2. For a single cut of an induced
# cycle this is 0,1, or (only on C5) 2. For the latter, the rim mask is
# exactly the complement a of F. Masks at distance 4 from a have slack 0.
for h in (3,4,5):
    even = [v for v in range(1<<h) if v.bit_count()%2 == 0]
    odd = [v for v in range(1<<h) if v.bit_count()%2 == 1]
    widths = {((u^v).bit_count()-1)//2 for u in even for v in odd}
    print("cycle length, attainable one-cut slacks",h,sorted(widths))
    if h==5:
        adj = {u:{v for v in even if (u^v).bit_count()==4} for u in even}
        print("C5 far-mask graph vertices,edges,triangles",
              len(adj),sum(map(len,adj.values()))//2,
              sum(len(adj[u]&adj[v]) for u in adj for v in adj[u])//6)
```
