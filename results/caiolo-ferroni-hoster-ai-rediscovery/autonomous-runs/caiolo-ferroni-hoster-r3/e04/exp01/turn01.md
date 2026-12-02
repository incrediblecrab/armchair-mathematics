```python
import itertools as it
import json
import math
import shutil
import tempfile
from collections import Counter, defaultdict, deque
from functools import lru_cache

import networkx as nx
import numpy as np

def edge(u, v):
    return (u, v) if u < v else (v, u)

def edges(g):
    return tuple(sorted(edge(u, v) for u, v in g.edges()))

def cubic_census(n):
    # A two-edge switch preserves degrees. Check completeness independently
    # below by counting labelled realizations, not by assuming connectivity
    # of the switch graph.
    seed = frozenset([edge(i, (i+1) % n) for i in range(n)] +
                     [(i, i+n//2) for i in range(n//2)])
    queue = deque()
    buckets = defaultdict(list)
    known = set()
    representatives = []

    def insert(es):
        if es in known:
            return
        known.add(es)
        a = np.zeros((n, n), dtype=np.int32)
        u, v = zip(*es)
        a[u, v] = a[v, u] = 1
        b = a @ a
        walks = []
        for k in range(3, 9):
            b = b @ a
            walks.append(b.diagonal().copy())
        colors = list(map(tuple, np.array(walks).T.tolist()))
        key = tuple(sorted(colors))
        g = nx.Graph()
        g.add_nodes_from((i, {"c": colors[i]}) for i in range(n))
        g.add_edges_from(sorted(es))
        for h in buckets[key]:
            if nx.is_isomorphic(g, h, node_match=lambda x, y: x["c"] == y["c"]):
                return
        buckets[key].append(g)
        representatives.append(g)
        queue.append(es)

    insert(seed)
    while queue:
        es = queue.popleft()
        for e, f in it.combinations(sorted(es), 2):
            a, b = e
            c, d = f
            if len({a, b, c, d}) != 4:
                continue
            for s, t in [(edge(a,c), edge(b,d)), (edge(a,d), edge(b,c))]:
                if s not in es and t not in es:
                    insert((es - {e,f}) | {s,t})
    return representatives

@lru_cache(None)
def labelled(degrees):
    if not degrees or not degrees[0]:
        return 1
    d, rest = degrees[0], degrees[1:]
    counts = Counter(rest)
    acc = 0
    for a in range(min(counts[1], d)+1):
        for b in range(min(counts[2], d-a)+1):
            c = d-a-b
            if c > counts[3]:
                continue
            nxt = ((3,)*(counts[3]-c) + (2,)*(counts[2]-b+c) +
                   (1,)*(counts[1]-a+b) + (0,)*(counts[0]+a))
            acc += (math.comb(counts[1],a)*math.comb(counts[2],b)*
                    math.comb(counts[3],c)*labelled(nxt))
    return acc

def connected_labelled(n):
    total = [labelled((3,)*k) for k in range(n+1)]
    conn = [0]
    for k in range(1, n+1):
        conn.append(total[k] - sum(math.comb(k-1,j-1)*conn[j]*total[k-j]
                                   for j in range(1,k)))
    return conn[n]

perms = tuple(it.permutations(range(3)))

def marked(g, role):
    es = edges(g)
    ix = {e:i for i,e in enumerate(es)}
    if role == "G":
        triples = {tuple(sorted(ix[e] for e in it.combinations(s,2)))
                   for s in it.combinations(sorted(g),3)
                   if all(e in ix for e in it.combinations(s,2))}
    else:
        # Enumerate both connected-shore and vertex-star cuts. In a
        # 3-edge-connected graph every cut of size three is a bond.
        stars = [sum(1 << i for i,e in enumerate(es) if v in e)
                 for v in range(len(g)-1)]
        cuts = [0]
        for s in stars:
            cuts += [k ^ s for k in cuts]
        triples = {tuple(i for i in range(len(es)) if k >> i & 1)
                   for k in cuts if k.bit_count() == 3}
    autos = [tuple(ix[edge(p[u],p[v])] for u,v in es)
             for p in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    remaining = set(triples)
    reps = []
    while remaining:
        t = min(remaining)
        images = {tuple(p[i] for i in t) for p in autos}
        orbit = {tuple(sorted(x)) for x in images}
        stabilizer = sorted(tuple(t.index(i) for i in x)
                            for x in images if tuple(sorted(x)) == t)
        reps.append((t, stabilizer, len(orbit)))
        remaining -= orbit
    assert sum(r[2] for r in reps) == len(triples)
    return dict(graph6=nx.to_graph6_bytes(g, header=False).decode().strip(),
                edges=es, marked=reps)

def maps(A, B):
    remaining = set(perms)
    ans = []
    while remaining:
        p = min(remaining)
        ans.append(p)
        remaining -= {tuple(b[p[a[i]]] for i in range(3)) for a in A for b in B}
    return ans

data = {}
for v, n in [(6,10), (5,12)]:
    allc = cubic_census(n)
    connected = [j for j in allc if nx.is_connected(j)]
    mass = sum(math.factorial(n) // sum(1 for _ in
               nx.isomorphism.GraphMatcher(j,j).isomorphisms_iter())
               for j in connected)
    assert mass == connected_labelled(n)
    Js = [marked(j,"J") for j in connected
          if nx.node_connectivity(j) >= 3 and not nx.check_planarity(j)[0]]
    Gs = [marked(g,"G") for g in nx.graph_atlas_g() if len(g) == v
          and nx.node_connectivity(g) >= 3 and any(nx.triangles(g).values())]
    data[str(n)] = dict(G=Gs, J=Js)
    raw = classes = 0
    for g,j in it.product(Gs,Js):
        for (_,a,ga), (_,b,jb) in it.product(g["marked"],j["marked"]):
            raw += 6*ga*jb
            classes += len(maps(a,b))
    print("v,n", (v,n), "connected cubic classes", len(connected),
          "verified labelled mass", mass, "eligible G,J", (len(Gs),len(Js)),
          "triangle,bond orbits", (sum(len(g["marked"]) for g in Gs),
                                   sum(len(j["marked"]) for j in Js)),
          "raw gluings", raw, "gluing orbits", classes, flush=True)
    print("J graph6:", " ".join(j["graph6"] for j in Js), flush=True)

with tempfile.NamedTemporaryFile(mode="w", prefix="chow3sum-", suffix=".json",
                                 dir=".", delete=False) as f:
    json.dump(data, f)
    print("census file", f.name, "C++ compiler", shutil.which("c++"))
```
