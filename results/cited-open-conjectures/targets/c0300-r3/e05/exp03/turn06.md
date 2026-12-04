```python
import itertools as it
from collections import Counter, defaultdict
import networkx as nx

codes = [
    "OqMB?KO?G@?A?B?@?AO?B", "OqMB?KO?GP?A?B?@?AO?B",
    "OhcGGc@?GCc@@@O?_?K?@", "OhcGGc@?G?_@?`?C__K@@",
    "OhcGGc@GI?_@?H?___K?H", "OhcGKCO@GA_@O@??c?G@H",
]
cores = [nx.from_graph6_bytes(s.encode()) for s in codes]
rim = tuple(range(16, 21))

def norm(t):
    t = tuple(t)
    return min(u[i:]+u[:i] for u in (t,t[::-1]) for i in range(len(t)))

def original_orders(G, paths):
    darts = [(a,b) for a in G for b in G[a]]
    idx = {d:i for i,d in enumerate(darts)}
    rev = [idx[b,a] for a,b in darts]
    base = [0]*len(darts)
    flips = []
    for b in G:
        ns = sorted(G[b])
        rows = []
        for i,a in enumerate(ns):
            base[idx[a,b]] = idx[b,ns[(i+1)%len(ns)]]
            rows.append((idx[a,b],idx[b,ns[i-1]]))
        if len(ns)==3:
            flips.append(rows)
    starts = {D:next(idx[v,u] for u in D for v in G[u] if v not in D) for D in paths}
    ans = defaultdict(set)
    for choices in it.product((0,1), repeat=len(flips)-1):
        p = base.copy()
        for flip,bit in zip(flips[1:],choices):
            if bit:
                for i,j in flip:
                    p[i] = j
        seen = bytearray(len(darts))
        nf = 0
        for d in range(len(darts)):
            if not seen[d]:
                nf += 1
                while not seen[d]:
                    seen[d] = 1
                    d = p[d]
        if nf != 2 - len(G) + G.number_of_edges():
            continue
        for D,d0 in starts.items():
            t = []
            d = d0
            while True:
                d = p[d]
                v = darts[d][1]
                if v not in D:
                    t.append(v)
                    d = rev[d]
                if d == d0:
                    break
            ans[D].add(norm(t))
    return ans

representatives = defaultdict(list)
totals = Counter()
classes = defaultdict(set)
sharp = Counter()
sharp_classes = defaultdict(set)
for ci,G in enumerate(cores):
    jobs = {}
    paths = {}
    for b in G:
        if G.degree(b)!=3:
            continue
        nb = sorted(G[b])
        jobs[b,] = [tuple([a,m,c,None,None]) for m in nb for a,c in [sorted(set(nb)-{m})]]
        for a,c in it.combinations(nb,2):
            D = (a,b,c)
            t = tuple(sorted((set(G[a]) | set(G[b]) | set(G[c]))-set(D)))
            if G.degree(a)==G.degree(c)==3 and len(t)==5 and not G.has_edge(a,c):
                paths[D] = t
                jobs[D] = [(t[0],)+u for u in it.permutations(t[1:]) if u[0]<u[-1]]
    exposed = original_orders(G,paths)
    for D,orders in jobs.items():
        H = G.copy()
        H.remove_nodes_from(D)
        kind = "vertex" if len(D)==1 else "path"
        small_edges = [tuple(comp) for comp in nx.connected_components(H) if len(comp)==2]
        for t in orders:
            R = H.copy()
            nx.add_cycle(R,rim)
            R.add_edges_from((v,u) for v,u in zip(rim,t) if u is not None)
            if not nx.check_planarity(R)[0]:
                continue
            scopes = ("all planar","exposed") if len(D)==1 or t in exposed[D] else ("all planar",)
            key = (len(R),R.number_of_edges(),nx.weisfeiler_lehman_graph_hash(R,iterations=6))
            reps = representatives[key]
            ix = next((i for i,L in enumerate(reps) if nx.is_isomorphic(L,R)),len(reps))
            if ix==len(reps):
                reps.append(R)
            gid = key,ix
            for scope in scopes:
                totals[scope,kind] += 1
                classes[scope,kind].add(gid)
            if kind!="path":
                continue
            for x,y in small_edges:
                Q = R.subgraph(set(R)-{x,y})
                match = next((i for i,K in enumerate(cores) if nx.is_isomorphic(Q,K)),None)
                if match is None:
                    continue
                rx, = set(R[x])-{y}
                ry, = set(R[y])-{x}
                adjacent = R.has_edge(rx,ry)
                for scope in scopes:
                    sharp[scope,ci,match,adjacent] += 1
                    sharp_classes[scope].add(gid)
                break

print("placements / distinct unmarked graphs:",
      [(k,totals[k],len(classes[k])) for k in sorted(totals)])
print("two-vertex ear on tight rim-containing core"
      " (scope, input core index, recovered core index, endpoints adjacent):",
      sorted(sharp.items()))
print("distinct unmarked boundary graphs:", {k:len(v) for k,v in sharp_classes.items()})
assert sum(v for (s,*_),v in sharp.items() if s=="exposed")==4
assert sum(v for (s,*_),v in sharp.items() if s=="all planar")==24
```
