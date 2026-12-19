```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import networkx as nx
import numpy as np

# Test a completion rule for the branch where K contains 2,3,4.
# R denotes any old vertex other than 0,1,5. The nine new vertices
# are Petersen minus t, of type A (neighbor of t) or B (nonneighbor).
def forced(x, y):
    if x == "0" or y == "0":
        return (y if x == "0" else x) in "15"
    if x in "15" and y in "15":
        return False
    if (x in "AB") != (y in "AB"):
        new, old = (x, y) if x in "AB" else (y, x)
        return old in "15" or new == "A"
    return None

words = Counter()
for w in product("R015AB", repeat=6):
    if any(w.count(c) > 1 for c in "015"):
        continue
    if not any(c in "15" for c in w) or not any(c in "AB" for c in w):
        continue
    if all((e := forced(w[i], w[j])) is None or e == (j == i + 1)
           for i, j in combinations(range(6), 2)):
        words[w.count("A"), w.count("B"), w.count("0")] += 1
print("mixed oriented P6 type words; (A,B,old 0) counts:", sorted(words.items()))
# A lone B can be replaced by old 0. Without 1 or 5, old R is a module.
modules = []
for k in range(2, 6):
    for S in combinations(range(6), k):
        if all(len({abs(i-j) == 1 for j in S}) == 1 for i in set(range(6))-set(S)):
            modules.append(S)
print("proper nonsingleton modules in P6:", modules)

def edges(g, seq, cycle=False):
    g.add_edges_from(zip(seq, seq[1:] + (seq[:1] if cycle else [])))

G = nx.Graph()
edges(G, list(range(6)), True)
P = [2, 6, 7, 8, 4]
edges(G, P)
G.add_edges_from([(6, 5), (8, 1)])
seed = G.copy()
t = (0, 1)
pairs = [q for q in combinations(range(5), 2) if q != t]
A = [9+i for i, q in enumerate(pairs) if set(t).isdisjoint(q)]
B = [9+i for i, q in enumerate(pairs) if not set(t).isdisjoint(q)]
for i, q in enumerate(pairs, 9):
    G.add_edges_from((i, j) for j in (range(1, 9) if i in A else [1, 5]))
    G.add_edges_from((i, j) for j, r in enumerate(pairs[:i-9], 9) if set(q).isdisjoint(r))
# Add a C4 module alongside 3 for the exterior guards 1 and 5.
old3 = list(G[3])
C = list(range(18, 22))
edges(G, C, True)
G.add_edges_from(product(old3, C))

def path_counts(g):
    counts = Counter()
    def grow(v, allowed, n):
        counts[n] += 1
        if n < 6:
            for z in allowed & set(g[v]):
                grow(z, allowed - set(g[v]), n+1)
    for s in g:
        grow(s, set(g)-{s}, 1)
    return {k: counts[k]//2 for k in (4, 5, 6)}

R = set(G)-{0}-set(G[0])
K = G.subgraph(R).copy()
print("seed path sets:", path_counts(seed), "A:", A, "B:", B)
print("whole graph n,m,connected,path sets:", len(G), G.number_of_edges(),
      nx.is_connected(G), path_counts(G))
print("K n,m,diameter,path sets:", len(K), K.number_of_edges(), nx.diameter(K), path_counts(K))
print("B is a common residual C6:", nx.is_connected(G.subgraph(B))
      and all(d == 2 for _, d in G.subgraph(B).degree())
      and all(not G.has_edge(v,u) and v != u for v in B for u in [3,P[2]]))
hole_hist = Counter()
for u in sorted(G):
    H = K.subgraph(R-{u}-set(G[u]))
    witness = None
    for k in (4,5,6):
        for S in combinations(sorted(H), k):
            if all(sum(z in H[v] for z in S) == 2 for v in S) and nx.is_connected(H.subgraph(S)):
                witness = S
                break
        if witness:
            break
    hole_hist[len(witness) if witness else 0] += 1
print("shortest residual hole orders over ALL guards:", sorted(hole_hist.items()))

# Greatest fixed point on all unrestricted ordered cop tuples, with
# bitsets of robber vertices. Report counts on unordered openings.
def game(g, d):
    verts = sorted(g)
    n = len(verts)
    nb = [[j for j,y in enumerate(verts) if x == y or g.has_edge(x,y)] for x in verts]
    closed = np.array([sum(1 << j for j in L) for L in nb], dtype=np.uint32)
    full = (1 << n)-1
    safe = np.full((n,)*d, full, dtype=np.uint32)
    for axis in range(d):
        sh = [1]*d
        sh[axis] = n
        safe &= (np.uint32(full)^closed).reshape(sh)
    reps = tuple(np.array(k) for k in zip(*combinations_with_replacement(range(n),d)))
    history = []
    while True:
        states = safe[reps]
        history.append((sum(int(z).bit_count() for z in states), int(np.count_nonzero(states))))
        reach = np.zeros_like(safe)
        for j in range(n):
            reach |= ((safe >> j) & 1)*closed[j]
        for axis in range(d):
            slab = np.moveaxis(reach,axis,0)
            reduced = np.stack([np.bitwise_and.reduce(slab[L],axis=0) for L in nb])
            reach = np.moveaxis(reduced,0,axis)
        nxt = safe & reach
        if np.array_equal(nxt,safe):
            break
        safe = nxt
    return history

for name,g,ds in [("K",K,[2,3]),("G",G,[1,2,3])]:
    for d in ds:
        print(name,d,"(safe states, nonempty openings) by round:",game(g,d))
```
