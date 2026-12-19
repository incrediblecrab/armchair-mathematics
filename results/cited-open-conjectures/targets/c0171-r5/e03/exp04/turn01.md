```python
from itertools import combinations
from functools import lru_cache
from math import isqrt
from collections import Counter
import networkx as nx

# h=3 implies that EVERY spanning tree has at most 5 leaves: a tree
# with L leaves has diameter <= n-L+1 and radius <= (n-L+2)//2.
# Thus Delta <= 5. First screen Delta <= 4 using the induced path
# on 2r-1 vertices and its four outsiders (r=1 is safe directly).
S = 10**8
def weights(a, b):
    q = 4*S*S*a*b
    z = isqrt(q)
    p = S*(a+b)
    return ((p-z-(z*z != q))//(a*b), (p-z+a*b-1)//(a*b))
W = {(a,b): weights(a,b)[1] for a in range(1,6) for b in range(1,6)}
# A nonleaf edge costs <= w(a,2)+w(b,2), w(a,b)=(1/sqrt(a)-1/sqrt(b))^2.
# Charge a leaf edge its support's w(d,2) and the residual to the leaf.
assert all(10*d*W[d,2] <= S*(d-2) for d in (2,3,4))
assert all(4*(W[1,d]-weights(d,2)[0]) <= S for d in (2,3,4))
# Path-vertex excess sum <= number of outsider-to-path edges.
# Each outsider of degree d costs <= (d+max(d-2,0))/10 + [d=1]/4,
# at most 3/5. There are at most two additional leaves (path endpoints).
print("Delta<=4: F <= 2/4 + 4*(3/5) = 29/10 < 3")

# For Delta=5 plant the full star centered at v. Growing a tree from
# this star may NEVER fork, since a fork gives a sixth leaf, retained
# on extension to a spanning tree. Each star neighbor has at most one
# outside neighbor. Each component outside N[v] is a path, attached
# only at its endpoints: start at any attachment and grow successively;
# two unused neighbors anywhere would fork. Singletons are allowed.
# Enumerate a superset: we need not test other spanning trees.
def partitions(k):
    def rec(i, blocks):
        if i == k:
            yield tuple(blocks)
            return
        for j in range(len(blocks)):
            yield from rec(i+1, blocks[:j]+[blocks[j]+(i,)]+blocks[j+1:])
        yield from rec(i+1, blocks+[(i,)])
    yield from rec(0, [])

def components(blocks):
    if not blocks:
        yield ()
        return
    a, rest = blocks[0], blocks[1:]
    # (star-neighbor group at first end, group at second end, path length)
    # Length 2 represents EVERY length >=2: extra 2--2 edges cost zero.
    for tail in components(rest):
        for length in (0,1,2):
            yield ((a,(),length),)+tail
    for j,b in enumerate(rest):
        for tail in components(rest[:j]+rest[j+1:]):
            for length in (1,2):
                yield ((a,b,length),)+tail

profiles = [[] for _ in range(6)]
for k in range(6):
    for blocks in partitions(k):
        for cc in components(blocks):
            ds = [0]*k
            internal = 0
            for a,b,length in cc:
                da,db = len(a)+(length>0),len(b)+1
                for i in a: ds[i] = da
                for i in b: ds[i] = db
                if length == 1: internal += W[da,db]
                if length == 2: internal += W[da,2]+W[2,db]
            if max(ds,default=0)<=5:
                profiles[k].append((tuple(ds),internal,cc))

@lru_cache(None)
def external(active_degrees):
    # Equal integer upper bounds can be combined without affecting screening.
    bins = Counter()
    best, example = -1, None
    for ds,t,cc in profiles[len(active_degrees)]:
        f = t+sum(W[a,b] for a,b in zip(active_degrees,ds))
        bins[f] += 1
        if f>best: best,example = f,cc
    return bins,best,example

tested = possible = 0
best, witness = -1,None
for H in nx.graph_atlas_g():
    if len(H)!=5: continue
    for k in range(6):
        for active in combinations(range(5),k):
            deg = [1+H.degree(i)+(i in active) for i in range(5)]
            if max(deg)>5: continue
            base = sum(W[5,d] for d in deg)+sum(W[deg[i],deg[j]] for i,j in H.edges())
            bins,top,cc = external(tuple(deg[i] for i in active))
            tested += sum(bins.values())
            possible += sum(count for t,count in bins.items() if t+base>3*S)
            if base+top>best:
                best = base+top
                witness = (list(H.edges()),active,cc)

edges,active,cc = witness
G = nx.Graph()
G.add_edges_from((5,i) for i in range(5))
G.add_edges_from(edges)
for a,b,length in cc:
    p = len(G)
    G.add_node(p)
    G.add_edges_from((active[i],p) for i in a)
    G.add_edges_from((p+j,p+j+1) for j in range(length))
    G.add_edges_from((active[i],p+length) for i in b)
hist = Counter(tuple(sorted((G.degree(i),G.degree(j)))) for i,j in G.edges())
assert sum(W[x]*m for x,m in hist.items())==best
print("Delta=5 profiles counted (not isomorphism classes):",tested)
print("Profiles not excluded by F<=3:",possible)
print("Certified uniform upper bound for F:",best,"/",S)
print("Top-bound representative: degree-pair counts",sorted(hist.items()))
print("Edges",sorted(tuple(sorted(e)) for e in G.edges()),"radius",nx.radius(G))
```
