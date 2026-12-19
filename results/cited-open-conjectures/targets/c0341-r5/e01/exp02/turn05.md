```python
from collections import Counter
from itertools import combinations, product
import networkx as nx

# H is the sole edge-minimal obstruction found in run 4. Expand its two
# length-3 chains as 0-4-5-3 and 1-6-7-2.
E = ((0,1),(0,2),(0,4),(4,5),(5,3),(1,6),(6,7),(7,2),(1,3),(2,3))
H = nx.Graph(E)
V = tuple(sorted(H))
assert V == tuple(range(8))

def coloring(G):
    palette = [x for x in range(32) if x.bit_count() == 2]
    assigned = {}
    def rec():
        if len(assigned) == len(G):
            return assigned.copy()
        options = [(v, [x for x in palette if all(not x & assigned[u]
                    for u in G[v] if u in assigned)]) for v in G if v not in assigned]
        v, xs = min(options, key=lambda item: (len(item[1]), -G.degree(item[0])))
        for x in xs:
            assigned[v] = x
            ans = rec()
            del assigned[v]
            if ans is not None:
                return ans
        return None
    return rec()

assert coloring(H) is None
for edge in E:
    G = H.copy()
    G.remove_edge(*edge)
    q = coloring(G)
    assert q is not None and all(x.bit_count() == 2 for x in q.values())
    assert all(not q[u] & q[v] for u,v in G.edges)

pents = [frozenset(s) for s in combinations(V,5)
         if all(d == 2 for _,d in H.subgraph(s).degree())]
assert len(pents) == 4
print('edge-critical non-(5:2)-colorable H; pentagons:', [sorted(s) for s in pents])

def has_short_odd(n, edges):
    adj = [0]*n
    for u,v in edges:
        assert u != v
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    # A closed walk of length 5 is two length-2 walks from the same
    # vertex joined by an edge. This also detects triangles.
    for u in range(n):
        S = 0
        for v in range(n):
            if adj[u] >> v & 1:
                S |= adj[v]
        if any(S >> v & 1 and adj[v] & S for v in range(n)):
            return True
    return False

def antipodal_crossing(b, edges):
    # Return two disjoint paths joining alternating rim endpoints. The
    # paths cannot both be drawn inside the disk (Jordan separation).
    if b != 6:
        return None
    G = nx.Graph(edges)
    paths = []
    for i in range(3):
        J = G.subgraph([v for v in G if v >= b or v in (i,i+3)])
        paths.append(list(nx.all_simple_paths(J,i,i+3)))
    for i,j in combinations(range(3),2):
        for p,q in product(paths[i],paths[j]):
            if set(p).isdisjoint(q):
                return p,q
    return None

def lifts(b):
    rim = tuple((v,(v+1)%b) for v in range(b))
    counts = Counter()
    types = Counter()
    sample = {}
    # 8 or None is not used as a graph label for a pole: None means
    # that the corresponding contracted rim class is absent from H.
    for a,c in product((None,)+V, repeat=2):
        if a is not None and a == c:
            continue
        marked = {v for v in (a,c) if v is not None}
        if any(not marked.intersection(s) for s in pents):
            continue  # An untouched pentagon would survive in the disk.
        counts['pole placements hitting all pentagons'] += 1
        ids = {v:b+i for i,v in enumerate(v for v in V if v not in marked)}
        fixed = list(rim)
        ports = []
        for u,v in E:
            if u in marked and v in marked:
                continue  # The rim itself already realizes the pole-pole edge.
            if u not in marked and v not in marked:
                fixed.append((ids[u],ids[v]))
                continue
            if v in marked:
                u,v = v,u
            ports.append((ids[v],0 if u == a else 1))
        for places in product(*(range(par,b,2) for _,par in ports)):
            counts['labeled lifts'] += 1
            es = fixed + [(x,y) for (x,_),y in zip(ports,places)]
            if has_short_odd(b+len(ids),es):
                continue
            counts['odd girth >=7'] += 1
            typ = tuple(sorted(H.degree(v) for v in marked))
            types[typ] += 1
            cross = antipodal_crossing(b,es)
            if cross is not None:
                counts['certified antipodal crossing'] += 1
                sample.setdefault(typ, (a,c,cross))
            # Independent exact check: a disk drawing would allow adding
            # this wheel hub in the exterior without crossing any edge.
            G = nx.Graph(es)
            G.add_edges_from((-1,v) for v in range(b))
            if nx.check_planarity(G)[0]:
                counts['passes exterior hub planarity'] += 1
                sample.setdefault('surviving lift', (a,c,es))
    print('rim',b,'counts',dict(counts),'odd-girth survivors by pole degrees',
          dict(types),'witnesses',sample,flush=True)
    return counts

results = [lifts(b) for b in (4,6)]
assert all(r['passes exterior hub planarity'] == 0 for r in results)
assert all(r['certified antipodal crossing'] == r['odd girth >=7'] for r in results)
print('No lift of H into either disk can have odd girth >=7.')
```
