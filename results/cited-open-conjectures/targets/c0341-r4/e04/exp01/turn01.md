```python
from collections import Counter, deque
from itertools import combinations
import networkx as nx

# Explicit sphere embedding of the induced support, with each face listed cyclically.
H = nx.Graph()
H.add_edges_from((i, (i + 1) % 4) for i in range(4))
h = [0, 1, 0, 1]  # Candidate homomorphism H -> C_11.
faces = []

def vertex(residue):
    v = len(h)
    h.append(residue % 11)
    H.add_node(v)
    return v

def forward_path(u, v, length):
    assert (h[u] + length - h[v]) % 11 == 0
    path = [u] + [vertex(h[u] + j) for j in range(1, length)] + [v]
    nx.add_path(H, path)
    return path

for t in range(2):
    a, b = (2 + t) % 4, t
    x, y, z, u, v, w = [vertex(h[a] + j) for j in (1, 1, 4, 2, 3, 3)]
    H.add_edges_from([(a,x), (a,y), (x,u), (y,u), (u,v), (u,w), (v,z), (w,z)])
    xy = forward_path(x, y, 11)
    vw = forward_path(v, w, 11)
    zb = forward_path(z, b, 7)
    faces += [xy + [a], xy + [u], vw + [u], vw + [z],
              [a,x,u,v] + zb + [(1+t) % 4],
              [a,y,u,w] + zb + [(3+t) % 4]]

assert (len(H), H.number_of_edges()) == (68, 78)
assert all((h[u]-h[v]) % 11 in (1,10) for u,v in H.edges())
sides = Counter()
links = {v: nx.Graph() for v in H}
for f in faces:
    assert len(f) == len(set(f)) == 13
    for i, v in enumerate(f):
        u, w = f[i-1], f[(i+1) % len(f)]
        sides[tuple(sorted((v,w)))] += 1
        links[v].add_edge(u,w)
assert sides == Counter({tuple(sorted(e)): 2 for e in H.edges()})
assert all(set(links[v]) == set(H[v]) and nx.is_connected(links[v])
           and all(d == 2 for _, d in links[v].degree()) for v in H)
assert len(H) - H.number_of_edges() + len(faces) == 2
print("Sphere embedding (V,E,face lengths):", len(H), H.number_of_edges(),
      dict(Counter(map(len, faces))))

# Enumerate unordered triples (the leg at each anchor is its opposite gap).
# Take orbits only under automorphisms preserving the specified facial cycles.
fi = {frozenset(f): i for i,f in enumerate(faces)}
autos = []
for m in nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter():
    images = [fi.get(frozenset(m[v] for v in f)) for f in faces]
    if None not in images:
        autos.append((m, images))
choices = {}
for i,f in enumerate(faces):
    for j,k,l in combinations(range(13), 3):
        A,B,C = f[j],f[k],f[l]
        choices[i,tuple(sorted((A,B,C)))] = ((A,B,C), (l-k,13+j-l,k-j))
remaining = set(choices)
orbit_sizes = Counter()
while remaining:
    i,abc = min(remaining)
    orb = {(im[i],tuple(sorted(m[v] for v in abc))) for m,im in autos}
    assert orb <= remaining
    orbit_sizes[len(orb)] += 1
    remaining -= orb
print("Embedded automorphisms, labeled choices, orbits, orbit-size histogram:",
      len(autos), len(choices), sum(orbit_sizes.values()), dict(sorted(orbit_sizes.items())))

# One fixed global distribution: its 11 atoms are the palette colors, with
# vertex v taking the five residues h[v]+{0,2,4,6,8} modulo 11.
palette = [sum(1 << x for x in s) for s in combinations(range(11),5)]
idx = {s:i for i,s in enumerate(palette)}
phi = [sum(1 << ((r+j) % 11) for j in (0,2,4,6,8)) for r in h]
assert all((phi[u] & phi[v]) == 0 for u,v in H.edges())
face_laws = []
for f in faces:
    law = Counter(sum(1 << i for i,v in enumerate(f) if phi[v] >> c & 1)
                  for c in range(11))
    assert sum(law.values()) == 11
    assert all(not (s & (((s << 1) & 8191) | (s >> 12))) for s in law)
    face_laws.append(law)

# Exact path projection: bit j is set iff a walk of exactly d disjointness
# steps reaches 5-set palette[j]. Intersect the three projections at the hub.
full = (1 << 11) - 1
nbr = []
for s in palette:
    comp = full ^ s
    nbr.append([idx[comp ^ (1 << j)] for j in range(11) if comp >> j & 1])
reach = {}
for s in set(phi):
    curr = {idx[s]}
    for d in range(1,12):
        curr = {v for u in curr for v in nbr[u]}
        reach[s,d] = sum(1 << v for v in curr)
hub_counts = Counter()
failures = []
for (i,abc),(anchors,legs) in choices.items():
    opt = (1 << len(palette)) - 1
    for v,d in zip(anchors,legs):
        opt &= reach[phi[v],d]
    n = opt.bit_count()
    hub_counts[n] += 1
    if not n:
        failures.append((i,anchors,legs,tuple(phi[v] for v in anchors)))
print("Number of compatible integral hub 5-sets -> labeled choices:",
      dict(sorted(hub_counts.items())))
print("Failed choices for this single integral global law:", len(failures),
      "first three:", failures[:3])

# Check odd girth by opposite-parity BFS even on the superposition of ALL
# alternatives. Every odd cycle hits H, since deleting H leaves a forest.
adj = [list(H[v]) for v in range(len(H))]
for anchors,legs in choices.values():
    hub = len(adj)
    adj.append([])
    for v,d in zip(anchors,legs):
        u = hub
        for _ in range(d-1):
            w = len(adj)
            adj.append([u])
            adj[u].append(w)
            u = w
        adj[u].append(v)
        adj[v].append(u)

def odd_return(adj, root):
    d = [-1] * (2*len(adj))
    d[2*root] = 0
    queue = deque([2*root])
    while queue:
        s = queue.popleft()
        for v in adj[s//2]:
            t = 2*v + (1 - s%2)
            if d[t] < 0:
                d[t] = d[s]+1
                if t == 2*root+1:
                    return d[t]
                queue.append(t)
    return float("inf")

base = [list(H[v]) for v in range(len(H))]
print("Opposite-parity BFS odd girths (H, all-alternatives superposition):",
      min(odd_return(base,v) for v in H), min(odd_return(adj,v) for v in H))
```
