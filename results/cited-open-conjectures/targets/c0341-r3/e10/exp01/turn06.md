```python
import itertools as it
import time
from collections import Counter, defaultdict
import networkx as nx

# Contract the unit edges, switching signs on one side of each bipartite
# component. Five or more unit edges have rank >=4, so at most 8 vertices remain.
# Between distinct components, prescribe distance 2 or 4 out of 6:
# p=2 accepts both; p=1,3 force one after switching. Inconsistent prescriptions
# on parallel edges give an odd signed walk of best cost 4, already fatal.
# Test all signed planar cores on <=8 components by triangulating and padding.
start = time.monotonic()
def flips(G):
    ok, emb = nx.check_planarity(G)
    assert ok
    for a,b in list(G.edges()):
        c = emb[a][b]["cw"]
        d = emb[a][b]["ccw"]
        if c != d and not G.has_edge(c,d):
            H = G.copy()
            H.remove_edge(a,b)
            H.add_edge(c,d)
            yield H

seed = nx.complete_graph(4)
for b in range(4,8):
    seed.add_edges_from((b,a) for a in (0,1,b-1))
reps = [seed]
seen = defaultdict(list)
def degkey(G): return tuple(sorted(d for _,d in G.degree()))
seen[degkey(seed)].append(seed)
for G in reps:
    for H in flips(G):
        bucket = seen[degkey(H)]
        if not any(nx.is_isomorphic(K,H) for K in bucket):
            bucket.append(H)
            reps.append(H)
assert len(reps) == 14

# Six unit cuts: use coordinate 0 for the two terminal classes (unused
# classes allowed), and each of the other five for one complementary cut.
words = [i for i in range(64) if i.bit_count()%2 == 0]
idx = {x:i for i,x in enumerate(words)}
adj = [[sum(1<<j for j,y in enumerate(words) if (x^y).bit_count() == d)
        for x in words] for d in (2,4)]
total = Counter()
firstfail = None
for graph_id,H in enumerate(reps):
    # Fix a triangle, then order vertices by the number of earlier neighbors.
    tri = max((t for t in it.combinations(H,3)
               if all(H.has_edge(a,b) for a,b in it.combinations(t,2))),
              key=lambda t:sum(H.degree(a) for a in t))
    order = list(tri)
    while len(order)<8:
        order.append(max(set(H)-set(order),
                         key=lambda a:(sum(H.has_edge(a,b) for b in order),H.degree(a),-a)))
    G = nx.relabel_nodes(H,{a:i for i,a in enumerate(order)})
    E = sorted(tuple(sorted(e)) for e in G.edges())
    tree = {(min(G[j],key=lambda i:(i>=j,i)),j) for j in range(1,8)}
    assert {(0,1),(0,2)} <= tree and all(i<j for i,j in tree)
    free = sorted(set(E)-tree)
    assert len(free)==11
    coord = {e:i for i,e in enumerate(free)}
    prev = [[(i,coord.get((i,j),-1)) for i in sorted(G[j]) if i<j] for j in range(8)]
    def sign(mask,k): return (mask>>k)&1 if k>=0 else 0
    stats = Counter()
    for mask in range(1<<11):
        # Complementing a word interchanges signs at that vertex. Hence it
        # suffices to check signatures zero on the fixed spanning tree.
        signatures = [[(i,sign(mask,k)) for i,k in p] for p in prev]
        labels = [idx[0],idx[3],idx[12 if sign(mask,coord[1,2]) else 5]]+[0]*5
        def extend(j):
            if j==8: return True
            options = (1<<32)-1
            for i,s in signatures[j]:
                options &= adj[s][labels[i]]
            while options:
                b = options & -options
                options -= b
                labels[j] = b.bit_length()-1
                if extend(j+1): return True
            return False
        if extend(3):
            codes = [words[x] for x in labels]
            assert all((codes[i]^codes[j]).bit_count()==2+2*sign(mask,coord.get((i,j),-1))
                       for i,j in E)
            stats["six unit cuts"] += 1
        else:
            stats["no six-unit certificate"] += 1
            if firstfail is None: firstfail=(E,free,mask)
    total.update(stats)
    print(graph_id,degkey(G),dict(stats),flush=True)
print("exact totals:",dict(total),"first failure:",firstfail,
      "seconds:",round(time.monotonic()-start,2))
```
