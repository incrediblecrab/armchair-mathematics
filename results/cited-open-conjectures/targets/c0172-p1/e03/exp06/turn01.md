```python
from collections import Counter
from itertools import combinations, product
import networkx as nx

# Facial triangles of Fig. 1, including 012. Keep the paper's local labels.
T = [
    (0,1,2), (0,1,7), (0,2,3), (0,3,4), (0,4,5), (0,5,6), (0,6,7),
    (1,7,9), (1,9,8), (1,8,2), (2,8,10), (2,10,11), (2,11,3),
    (3,11,4), (4,11,12), (4,12,5), (5,12,6), (6,12,10),
    (10,12,11), (6,10,13), (6,13,7), (7,13,9), (9,13,8), (8,13,10)
]

def canonical(w):
    w = tuple(w)
    return min(a[i:] + a[:i] for a in (w, w[::-1]) for i in range(len(w)))

def facial_walks(rot):
    darts = {(v, u) for v in rot for u in rot[v]}
    faces = []
    while darts:
        start = min(darts)
        v, u = start
        face = []
        while True:
            darts.remove((v, u))
            face.append(v)
            around = rot[u]
            v, u = u, around[around.index(v) - 1]
            if (v, u) == start:
                break
        assert len(set(face)) == len(face)
        faces.append(canonical(face))
    assert len(set(faces)) == len(faces)
    return set(faces)

def rotation(G):
    planar, emb = nx.check_planarity(G)
    assert planar
    emb.check_structure()
    return {v: list(emb.neighbors_cw_order(v)) for v in G}

G = nx.Graph()
for t in T:
    G.add_edges_from(combinations(t, 2))
assert facial_walks(rotation(G)) == {canonical(t) for t in T}
assert {v for v in G if G.degree(v) == 4} == {3,5,9}
assert min(dict(G.degree()).values()) == 4

# Copy index i = 0,1,2. Before gluing, local j has global label 14*i+j.
ident = {15:0, 28:0, 14:1, 30:1, 16:2, 29:21}
def g(i,j):
    n = 14*i+j
    return ident.get(n,n)

B = nx.Graph()
for i, deleted_edge in enumerate([(0,1), (0,1), (0,2)]):
    for x,y in G.edges:
        if {x,y} != set(deleted_edge):
            B.add_edge(g(i,x), g(i,y))
B.add_edge(0,1)
rot = rotation(B)
bf = facial_walks(rot)
assert (len(B), B.number_of_edges(), len(bf)) == (36,102,68)
assert all(len(f) == 3 for f in bf)
P = [g(i,j) for i in range(3) for j in (3,5,9)]
assert len(set(P)) == 9 and B.subgraph(P).number_of_edges() == 0
assert all(B.degree(v) == 4 for v in P)
rims = [canonical(rot[v]) for v in P]
frame = B.copy()
frame.remove_nodes_from(P)
ff = facial_walks({v:[u for u in rot[v] if u in frame] for v in frame})
surv = {f for f in bf if set(f).isdisjoint(P)}
assert len(set(rims)) == 9 and ff == surv | set(rims)
assert nx.is_connected(frame) and len(frame)-frame.number_of_edges()+len(ff) == 2
print("B and frame (vertices,edges,face-length histogram):",
      (len(B),B.number_of_edges(),dict(Counter(map(len,bf)))),
      (len(frame),frame.number_of_edges(),dict(Counter(map(len,ff)))))
print("Puncture and cyclic rim:", list(zip(P,rims)))

covered = set().union(*map(set,surv))
inc = Counter(v for f in surv for v in f)
print("Frame vertices by number of incident surviving facial triangles:",
      sorted(Counter(inc[v] for v in frame).items()))
cover_template = [(0,6,7), (1,2,8), (4,11,12), (6,10,13)]
cover = {canonical([g(i,j) for j in f]) for i in range(3) for f in cover_template}
print("Four local triangles per copy are actual surviving faces and cover frame:",
      cover <= surv and set().union(*map(set,cover)) == set(frame))

hist = Counter()
for outer in range(9):
    others = [j for j in range(9) if j != outer]
    for bits in product(range(2), repeat=8):
        cov = covered.copy()
        for j, is_path in zip(others,bits):
            if is_path:
                cov.update(rims[j])
        hist[len(set(frame)-cov)] += 1
print("Specifications by number of uncovered frame vertices:", sorted(hist.items()))

# Check the local transfer from an auxiliary proper coloring to an actual
# neighborhood-valid fill. Only the auxiliary coloring must be proper.
def nb_ok(adj, col):
    return all(len({col[u] for u in N}) >= min(3,len(N)) for N in adj)

def wheel(guarded):
    H = nx.cycle_graph(4)
    H.add_edges_from((4,i) for i in range(4))
    if guarded:
        for i in range(4):
            H.add_edges_from((5+i,j) for j in (i,(i+1)%4,4))
    return [set(H[v]) for v in range(len(H))]

path_adj = wheel(True)
checks = Counter()
for w in product(range(4), repeat=4):
    if any(w[i] == w[(i+1)%4] for i in range(4)):
        continue
    missing = set(range(4)) - set(w)
    if missing:  # auxiliary hub; final guarded path has two edges
        for c in missing:
            guards = [next(iter(set(range(4))-{c,w[i],w[(i+1)%4]}))
                      for i in range(4)]
            assert nb_ok(path_adj, list(w)+[c]+guards)
        checks["path rim words"] += 1
    if w[0] != w[2]:  # auxiliary diagonal 0--2; final unguarded hub
        assert len(set(w)) >= 3
        checks["hub rim words"] += 1
print("Checked local transfers:", dict(checks))
```
