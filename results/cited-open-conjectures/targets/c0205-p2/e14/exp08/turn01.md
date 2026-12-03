```python
from collections import Counter
from itertools import combinations_with_replacement
from functools import lru_cache
import networkx as nx

# Project the insertion search onto its 15 old high-high entries F.
# The final nine high vertices per shore have degree 5, including the
# protected cell at the two marked vertices. F is the heavy-arc forest
# under the required matching. Its 18 vertices give exactly 3 components.
#
# At an endpoint v put c(v,e) = size of the OPPOSITE witness side minus 1.
# Its entries other than the endpoint of e are all zeros in v's line.
# Witness disjointness at v gives sum_e c(v,e) <= 12, and on an edge
# c(v,e)+c(w,e)=13. A tree of size n thus has slack 13-n.
#
# In a witness with same-side size t <= 3 at least one nonendpoint
# must be low: t=1 is impossible by degree 5; t=2 leaves room for
# only 4 neighbors for the nonendpoint; at t=3 two high nonendpoints
# would have the same 5 neighbors. Neither twin can have an F-edge:
# add its twin to a tight witness row set for that edge, contradicting
# expansion (the opposite high endpoint precludes opposite size 1).
# Two F-isolates consume 24 slack, whereas the global slack is 21.
#
# A low nonendpoint needs >=4-Delta high neighbors, Delta being the
# maximum degree of the three remaining low-low entries on this shore.
# Outside the opposite witness side there are t+2 vertices, including
# v's 4 other neighbors. Thus at most d_F(v)+marked(v)-1+(t-2)
# of those vertices are high. This bounds c(v,e) for each incidence.

def canon(adj, r, parent, colors):
    return (colors[r], tuple(sorted(canon(adj, w, r, colors)
                                    for w in adj[r] if w != parent)))

types = []
by_size = {}
for n in range(1, 14):
    types_n = []
    trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for G in trees:
        if max(dict(G.degree()).values()) > 5:
            continue
        adj = tuple(tuple(G[v]) for v in range(n))
        col0 = nx.algorithms.bipartite.color(G)
        centers = nx.center(G)
        prev = None
        for flip in range(2):
            col = tuple(col0[v] ^ flip for v in range(n))
            key = min(canon(adj, r, -1, col) for r in centers)
            if key == prev:
                continue
            prev = key
            nr = col.count(0)
            if nr > 9 or n-nr > 9:
                continue
            parent = [-1]*n
            order = [0]
            for v in order:
                for w in adj[v]:
                    if w != parent[v]:
                        parent[w] = v
                        order.append(w)
            types_n.append(len(types))
            types.append((n, nr, adj, col, parent, order))
    by_size[n] = types_n

@lru_cache(None)
def component(i, dr, dc):
    # Return possible 2-bit mark sets (which shores carry their mark
    # in this component). Marks in the same component must be a nonedge.
    n, nr, adj, col, parent, order = types[i]
    ok = set()
    for a in [-1] + [v for v in range(n) if col[v] == 0]:
        for b in [-1] + [v for v in range(n) if col[v] == 1]:
            flag = int(a >= 0) + 2*int(b >= 0)
            if flag in ok or (a >= 0 and b in adj[a]):
                continue
            used = [0]*n
            for v in reversed(order):
                d = len(adj[v])
                dh = d + int(v == a or v == b)
                if dh > 5 or used[v] > 12:
                    break
                delta = dc if col[v] else dr
                tmin = max(2, min(4, 7-delta-dh))
                if parent[v] >= 0:
                    cap = min(12-used[v], 14-tmin)
                    used[parent[v]] += 13-cap
                    # The child's minimum demand must also fit the
                    # parent's own incidence bound on this edge.
                    p = parent[v]
                    dp = len(adj[p]) + int(p == a or p == b)
                    pmin = max(2, min(4, 7-(dc if col[p] else dr)-dp))
                    if 13-cap > 14-pmin:
                        break
            else:
                ok.add(flag)
    return tuple(sorted(ok))

def markable(opts):
    reach = {0}
    for o in opts:
        reach = {i | j for i in reach for j in o if not (i & j)}
    return 3 in reach

# A zero rectangle with size sum >=15 violates expansion. In the 8x8
# low-low block this prohibits covering all 3 entries with one vertex.
# The possible ordered pairs of maximum degrees are exactly these four.
shapes = [(1,1),(1,2),(2,1),(2,2)]
hist = Counter()
parts = Counter()
for ns in combinations_with_replacement(range(1,14), 3):
    if sum(ns) != 18:
        continue
    for i in by_size[ns[0]]:
        for j in by_size[ns[1]]:
            if ns[0] == ns[1] and j < i:
                continue
            need = 9-types[i][1]-types[j][1]
            for k in by_size[ns[2]]:
                if types[k][1] != need or (ns[1] == ns[2] and k < j):
                    continue
                ids = (i,j,k)
                mask = sum((1 << h) for h,(dr,dc) in enumerate(shapes)
                           if markable([component(t,dr,dc) for t in ids]))
                hist[mask] += 1
                parts[ns, bool(mask)] += 1
print("unmarked colored forest types before packing:",sum(hist.values()))
print("packing survivors by low-low max-degree pair:",
      {s:sum(c for m,c in hist.items() if m & (1<<h)) for h,s in enumerate(shapes)})
print("component order triples (before,after any shape):",
      [(ns,parts[ns,False]+parts[ns,True],parts[ns,True])
       for ns in sorted(set(k[0] for k in parts))])
```
