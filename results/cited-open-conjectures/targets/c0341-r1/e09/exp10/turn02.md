```python
from collections import Counter
from itertools import combinations
from math import prod
import networkx as nx

def key(xs):
    return tuple(sorted(xs))

def certify(name, G, holes, colors, symmetries):
    n = len(G)
    assert set(G) == set(range(n))
    pairs = [key((h[i], h[i+4])) for h in holes for i in range(4)]
    assert len(set(pairs)) == len(pairs)
    assert nx.is_bipartite(G)
    assert all(nx.shortest_path_length(G, u, v) == 4 for u, v in pairs)
    for h in holes:
        assert len(set(h)) == 8 and all(G.has_edge(h[i-1], h[i]) for i in range(8))

    # Every placement is a subdivision of a subgraph of this planar hub graph.
    hubs = G.copy()
    for j, h in enumerate(holes):
        hubs.add_edges_from((n+j, v) for v in h)
    assert nx.check_planarity(hubs)[0]

    # Color even the supergraph containing all four private paths per hole.
    M = [m for m in range(32) if m.bit_count() == 2]
    allpaths = G.copy()
    C = list(colors)
    overlaps = Counter()
    for u, v in pairs:
        t = (C[u] & C[v]).bit_count()
        assert t <= 1
        overlaps[t] += 1
        a, b = next((a,b) for a in M for b in M
                    if not (C[u]&a or a&b or b&C[v]))
        i = len(C)
        C.extend((a,b))
        allpaths.add_edges_from(((u,i),(i,i+1),(i+1,v)))
    assert len(C) == len(allpaths) and all(c in M for c in C)
    assert all(not C[u]&C[v] for u,v in allpaths.edges)

    lift = nx.Graph()
    for u,v in allpaths.edges:
        for i in (0,1):
            lift.add_edge((u,i),(v,1-i))
    odd = min(nx.shortest_path_length(lift,(u,0),(u,1)) for u in allpaths)
    assert odd == 7

    # Burnside count, using the induced permutation on individual pairs.
    pairid = {e:i for i,e in enumerate(pairs)}
    fixed = []
    actions = set()
    for s in symmetries:
        f = tuple(pairid[key((s[u],s[v]))] for u,v in pairs)
        assert f not in actions
        actions.add(f)
        step = [f[4*j]//4 for j in range(len(holes))]
        assert all(f[4*j+d]//4 == step[j] for j in range(len(holes)) for d in range(4))
        seen, factors = set(), []
        for j in range(len(holes)):
            if j in seen:
                continue
            k, length = j, 0
            while k not in seen:
                seen.add(k)
                length += 1
                k = step[k]
            assert k == j
            options = 0
            for d in range(4):
                z = 4*j+d
                for _ in range(length):
                    z = f[z]
                options += (z == 4*j+d)
            factors.append(options)
        fixed.append(prod(factors))
    assert sum(fixed) % len(fixed) == 0
    print(name, "labeled placements",4**len(holes),"symmetries",len(fixed),
          "orbits",sum(fixed)//len(fixed),"overlap histogram",dict(sorted(overlaps.items())),
          "all-path supergraph odd girth",odd,
          "verified (5:2) on all-path supergraph (n,m)",(len(allpaths),len(allpaths.edges)),
          "individual placement (n,m)",(n+2*len(holes),len(G.edges)+3*len(holes)))

G = nx.Graph()
port = lambda x,y,d: 4*(4*y+x)+d
xy, gridC = [], []
for y in range(4):
    for x in range(4):
        for d,(dx,dy) in enumerate(((0,-1),(1,0),(0,1),(-1,0))):
            xy.append((4*x+dx,4*y+dy))
            base = (0,2) if d%2 else (3,4)
            gridC.append(sum(1 << ((i+x+2*y)%5) for i in base))
            G.add_edge(port(x,y,d),port(x,y,(d+1)%4))
        if x:
            G.add_edge(port(x-1,y,1),port(x,y,3))
        if y:
            G.add_edge(port(x,y-1,2),port(x,y,0))
holes = [[port(x,y,1),port(x+1,y,3),port(x+1,y,2),port(x+1,y+1,0),
          port(x+1,y+1,3),port(x,y+1,1),port(x,y+1,0),port(x,y,2)]
         for y in range(3) for x in range(3)]
grid_syms = []
index = {p:i for i,p in enumerate(xy)}
for flip in (0,1):
    for r in range(4):
        s = {}
        for u,(x,y) in enumerate(xy):
            if flip:
                x = 12-x
            for _ in range(r):
                x,y = 12-y,x
            s[u] = index[x,y]
        grid_syms.append(s)
certify("GRID",G,holes,gridC,grid_syms)

A = lambda i: 1+i%5
B = lambda i: 6+i%5
I = nx.Graph()
rings = []
for i in range(5):
    rings.extend(((A(i),A(i+1)),(B(i),B(i+1))))
    I.add_edges_from(((0,A(i)),(11,B(i)),(A(i),B(i)),(A(i+1),B(i))))
I.add_edges_from(rings)
tri = [t for t in combinations(range(12),3) if all(I.has_edge(*e) for e in combinations(t,2))]
kept = sorted(set(map(key,I.edges))-set(map(key,rings)))
F = {t:12+i for i,t in enumerate(tri)}
E = {e:32+i for i,e in enumerate(kept)}
Q = nx.Graph()
for e,c in E.items():
    Q.add_edges_from((c,v) for v in e)
    Q.add_edges_from((c,f) for t,f in F.items() if set(e)<=set(t))
octs = []
for u,v in rings:
    z,w = sorted(set(I[u]) & set(I[v]),key=lambda j:j not in (0,11))
    octs.append([u,E[key((u,z))],F[key((u,v,z))],E[key((v,z))],
                 v,E[key((v,w))],F[key((u,v,w))],E[key((u,w))]])
ico_syms = []
for p in nx.algorithms.isomorphism.GraphMatcher(I,I).isomorphisms_iter():
    if {p[0],p[11]} != {0,11}:
        continue
    s = dict(p)
    s.update({f:F[key(p[v] for v in t)] for t,f in F.items()})
    s.update({c:E[key(p[v] for v in e)] for e,c in E.items()})
    ico_syms.append(s)
icoC = [12,12,9,10,12,10,10,9,24,9,24,24,
        12,12,12,12,6,10,24,12,3,10,24,10,9,12,10,24,24,24,24,24,
        3,18,17,17,17,17,3,20,20,20,5,3,18,20,5,5,6,3,6,3]
certify("ICO",Q,octs,icoC,ico_syms)
```
