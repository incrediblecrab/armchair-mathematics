```python
from collections import Counter, defaultdict, deque
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

seeds = [
    'C~', 'IJ?kcUCQG', 'IIOkcUCKG', 'IF`?W]_WG', 'KFoGGGB?|?K@',
    'MBOGcUCGK?GBH??a_', 'MJo?GG@?|?Q@B??g_', 'MFo??GB?|?K@B?@__',
    'MFo?GG@?|?K@B??g_', 'MFo?GGB?t?K@B??K_'
]

def colour(G,k):
    n = len(G)
    def x(v,h): return 1+v*k+h
    F = []
    top = n*k
    for v in range(n):
        row = [x(v,h) for h in range(k)]
        F.append(row)
        F.extend([-a,-b] for a,b in combinations(row,2))
        for h in range(1,k):
            F.append([-x(v,h)]+[x(u,h-1) for u in range(v)])
    for a,b in G.edges:
        F.extend([-x(a,h),-x(b,h)] for h in range(k))
    for v in G:
        N = sorted(G[v])
        if len(N)!=3: continue
        F.extend([-x(u,h) for u in N] for h in range(k))
        eq = []
        for a,b in combinations(N,2):
            top += 1
            eq.append(top)
            F.extend([-top,-x(a,h),x(b,h)] for h in range(k))
        F.append(eq)
    with Solver(name='g3', bootstrap_with=F) as s:
        if not s.solve(): return None
        M = set(s.get_model())
    c = [next(h for h in range(k) if x(v,h) in M) for v in range(n)]
    assert all(c[a]!=c[b] for a,b in G.edges)
    assert all(len({c[u] for u in G[v]})==2 for v in G if G.degree(v)==3)
    return c

def key(G):
    profiles = []
    for v in G:
        layers = defaultdict(list)
        for u,i in nx.single_source_shortest_path_length(G,v).items():
            layers[i].append(G.degree(u))
        profiles.append(tuple(tuple(sorted(layers[i])) for i in range(len(layers))))
    return tuple(sorted(profiles))

def lattice(seed):
    root = nx.from_graph6_bytes(seed.encode())
    seen = defaultdict(list)
    q = deque()
    def push(H):
        J = nx.convert_node_labels_to_integers(H,ordering='sorted')
        B = seen[key(J)]
        if any(nx.is_isomorphic(J,I) for I in B): return
        B.append(J)
        q.append(J)
    push(root)
    counts = Counter()
    critical = []
    rejected = []
    while q:
        H = q.popleft()
        if colour(H,4) is not None:
            counts['4-SAT'] += 1
            continue
        c = colour(H,len(H))
        if c is not None:
            print("GAP seed",repr(seed),"core edges",sorted(H.edges),
                  "core colouring in numerical vertex order",c,flush=True)
            return True
        counts['unrestricted-UNSAT'] += 1
        rejected.append((len(H),H.number_of_edges()))
        children = []
        for a,b in list(H.edges):
            J = H.copy()
            J.remove_edge(a,b)
            for S in nx.connected_components(J):
                children.append(J.subgraph(S))
        for J in children: push(J)
        if all(colour(nx.convert_node_labels_to_integers(J),4) is not None
               for J in children):
            critical.append((len(H),H.number_of_edges(),
                             nx.to_graph6_bytes(H,header=False).strip().decode()))
    print("seed",repr(seed),"distinct connected nodes",dict(counts),
          "rejection profile",sorted(Counter(rejected).items()),
          "edge-minimal rejections",critical,flush=True)
    return False

for seed in seeds:
    if lattice(seed): break
```
