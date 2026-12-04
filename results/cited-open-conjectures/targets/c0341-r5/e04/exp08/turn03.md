```python
from itertools import permutations, combinations
from math import prod
from collections import Counter
import numpy as np
from pysat.solvers import Solver

axes = (1, 2, 4)
edges = sorted((u, u^h) for u in range(8) for h in axes if u < (u^h))
ei = {e:i for i,e in enumerate(edges)}
def ix(u,v):
    return ei[min(u,v),max(u,v)]
faces = [(z,z^p,z^p^q,z^q)
         for h in axes for p,q in [tuple(t for t in axes if t != h)]
         for z in (0,h)]
ids = np.arange(3**12, dtype=np.int32).reshape((3,)*12)
canonical = ids.copy()
for perm in permutations(axes):
    for flip in range(8):
        g = [flip ^ sum(perm[i] for i in range(3) if u & (1<<i)) for u in range(8)]
        np.minimum(canonical, ids.transpose([ix(g[u],g[v]) for u,v in edges]), out=canonical)
reps, mult = np.unique(canonical,return_counts=True)
lengths = 1 + np.column_stack(np.unravel_index(reps,ids.shape))
fl = np.column_stack([lengths[:,[ix(f[i-1],f[i]) for i in range(4)]].sum(1) for f in faces])
qual = (fl != 5).all(1)
bip = (fl % 2 == 0).all(1)

# Precompute actual color pairs on the three fresh vertices of a patch.
pairs = [i for i in range(32) if i.bit_count() == 2]
walk = {(a,x):(p,q) for a in pairs for x in pairs for p in pairs for q in pairs
        if not (a&p or p&q or q&x)}
assert all(((a,x) in walk) == (a!=x) for a in pairs for x in pairs)
extension = {(a,c,d):(x,*walk[a,x]) for a in pairs for c in pairs for d in pairs
             for x in pairs if not (x&c or x&d) and (a,x) in walk}

def base(lens):
    n = 8
    E, paths = [], {}
    for (u,v),k in zip(edges,lens):
        path = [u,*range(n,n+k-1),v]
        n += k-1
        paths[u,v],paths[v,u] = path,path[::-1]
        E.extend(zip(path,path[1:]))
    adj = [set() for _ in range(n)]
    for u,v in E:
        adj[u].add(v); adj[v].add(u)
    short = [s | {a for c in s for d in adj[c] for a in adj[d]} for s in adj]
    opts = []
    for f in faces:
        rim = sum((paths[f[i],f[(i+1)%4]][:-1] for i in range(4)),[])
        opts.append([(a,b,c,d,a not in short[b]) for i,b in enumerate(rim)
                     for c,d in [(rim[i-1],rim[(i+1)%len(rim)])] for a in rim
                     if a not in (b,c,d) and a not in adj[c] and a not in adj[d]])
    return n,E,adj,opts

def assign(n,E,adj,opts,is_bip):
    if is_bip:
        mask = [0]*n
        mask[0] = 3
        stack = [0]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if not mask[v]:
                    mask[v] = 15^mask[u]
                    stack.append(v)
        return mask
    def var(v,j): return 1+5*v+j
    clauses = []
    for u in range(n):
        pos = [var(u,j) for j in range(5)]
        clauses.extend([pos[:j]+pos[j+1:] for j in range(5)])
        clauses.extend([[-p,-q,-r] for p,q,r in combinations(pos,3)])
    for u,v in E:
        clauses.extend([[-var(u,j),-var(v,j)] for j in range(5)])
    u,v = E[0]
    clauses.extend([[var(u,0)],[var(u,1)],[var(v,2)],[var(v,3)]])
    triples = sorted({tuple(sorted((a,c,d))) for row in opts for a,b,c,d,active in row if active})
    for i,t in enumerate(triples):
        y = [5*n+5*i+j+1 for j in range(5)]
        clauses.append(y)
        clauses.extend([[-y[j],-var(u,j)] for j in range(5) for u in t])
    with Solver(name='g4',bootstrap_with=clauses) as solver:
        assert solver.solve()
        model = {p for p in solver.get_model() if p>0}
    return [sum(1<<j for j in range(5) if var(u,j) in model) for u in range(n)]

# Count placements on labeled cube edges, but solve only on orbit reps.
# Distinguish the face, middle vertex b, and anchor a; c,d are unordered.
counts = Counter()
repcounts = Counter()
best = None
for i in np.flatnonzero(qual):
    lens = tuple(map(int,lengths[i]))
    n,E,adj,opts = base(lens)
    mask = assign(n,E,adj,opts,bip[i])
    assert all(t in pairs for t in mask) and all(not(mask[u]&mask[v]) for u,v in E)
    for row in opts:
        for a,b,c,d,_ in row:
            x,p,q = extension[mask[a],mask[c],mask[d]]
            assert not (x&mask[c] or x&mask[d] or mask[a]&p or p&q or q&x)
    sizes = [len(row) for row in opts]
    act = [sum(t[-1] for t in row) for row in opts]
    vals = dict(bases=1, admissible_single=sum(sizes), nonredundant_single=sum(act),
                optional_placements=prod(1+s for s in sizes),
                six_patches=prod(sizes), six_nonredundant=prod(act))
    for k,v in vals.items():
        counts[k] += int(mult[i])*v
        repcounts[k] += v
    if not bip[i] and min(act)>0 and (best is None or (n,lens)<best[:2]):
        chosen = [next(t[:4] for t in row if t[-1]) for row in opts]
        new = [extension[mask[a],mask[c],mask[d]] for a,b,c,d in chosen]
        best = (n,lens,tuple(mask),chosen,new)
print("representative counts:",dict(repcounts))
print("labeled counts:",dict(counts))
print("smallest six-nonredundant nonbipartite example:")
print("n, lengths, base masks, (a,b,c,d) by face, fresh (x,p,q) masks for a-p-q-x:",best)
if best is not None:
    import networkx as nx
    n,lens,mask,chosen,new = best
    _,E,_,_ = base(lens)
    G = nx.Graph(E)
    for i,(a,b,c,d) in enumerate(chosen):
        x,p,q = range(n+3*i,n+3*i+3)
        G.add_edges_from([(x,c),(x,d),(a,p),(p,q),(q,x)])
    P = nx.Graph()
    for u,v in G.edges:
        for h in range(2):
            P.add_edge((u,h),(v,1-h))
    print("full example vertices, edges, planar, odd girth:",
          len(G),G.number_of_edges(),nx.check_planarity(G)[0],
          min(nx.shortest_path_length(P,(u,0),(u,1)) for u in G))
```
