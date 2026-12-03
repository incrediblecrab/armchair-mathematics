```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
import networkx as nx

# (k,m)=(6,10), so p=10-floor(10/10)=9 and strict savings need
# at least 37 complement edges. An anchored witness has four unused
# vertices and at most ten missing path chords. Thus 4*Delta+11>=37:
# the only possible maximum complement degrees are 7 and 8.
# This run exhausts Delta=8, rooting all eight missing-edge anchors at v.
def bits(S):
    while S:
        b = S & -S
        yield b.bit_length()-1
        S ^= b

def contains(A, s, k=6):
    n = len(A)
    full = (1 << n)-1
    def path(u, left, need):
        if not need:
            return True
        return any(path(j, left ^ (1 << j), need-1) for j in bits(A[u] & left))
    def centers(C, common, need):
        if common.bit_count() < need+k or C.bit_count() < need:
            return False
        if not need:
            return any(path(j, common ^ (1 << j), k-1) for j in bits(common))
        while C.bit_count() >= need:
            b = C & -C
            C ^= b
            a = A[b.bit_length()-1]
            if centers(C & a, common & a, need-1):
                return True
        return False
    eligible = sum(1 << i for i,d in enumerate(A) if d.bit_count() >= s+k-1)
    return centers(eligible, full, s)

def exact_L(A):
    return next((r for r in range(len(A)-6, -1, -1) if contains(A,r)), -1)

# v=0, X=N_complement(v)={1,...,8}, B=V\({v} union X), |B|=s+1.
# For each x in X, B must contain a common s-clique for v,x.
# Hence all complement edges in B have a common one-vertex cover.
# If B has a single complement edge, all vertices outside this edge
# are universal in G. If B has >=2, its cover is unique, say a;
# all B\{a} must be complement leaves of a, and X can miss only a in B.
# Otherwise B is a clique and each x misses at most one label b in B.
def host(s, D, insideB):
    n = s+10
    A = [(1 << n)-1 ^ (1 << i) for i in range(n)]
    missing = ([(0,x) for x in range(1,9)]
               + [(x+1,y+1) for x,y in combinations(range(8),2) if not D.has_edge(x,y)]
               + insideB)
    for i,j in missing:
        A[i] ^= 1 << j
        A[j] ^= 1 << i
    return A,missing

stats = defaultdict(Counter)
def check(s,D,F,kind):
    A,missing = host(s,D,F)
    if len(missing)<37 or not all(1 <= len(A)-1-a.bit_count() <= 8 for a in A):
        return
    c = stats[kind,s]
    c["retained"] += 1
    if contains(A,s):
        c["already_contains"] += 1
        return
    for i,(u,v) in enumerate(missing):
        A[u] ^= 1 << v
        A[v] ^= 1 << u
        ok = contains(A,s)
        A[u] ^= 1 << v
        A[v] ^= 1 << u
        if not ok:
            c["failed_root_anchor" if i<8 else "failed_other_edge"] += 1
            return
    c["saturated"] += 1
    post = []
    for u,v in missing:
        A[u] ^= 1 << v
        A[v] ^= 1 << u
        post.append(exact_L(A))
        A[u] ^= 1 << v
        A[v] ^= 1 << u
    print("COUNTEREXAMPLE:", s, "complement", missing, "edges",comb(len(A),2)-len(missing),
          "RHS",comb(s,2)+10*s+9,"L",exact_L(A),"post",post,flush=True)

# In the clique case, t unlabeled x's (adjacent to all B) give
# |E(G[X])|+t<=7. Each of the s+1 labels must occur (no universal).
# In the star case, let t count x missing a. Then t+s<=8 and
# |E(G[X])|<=t+s-1<=7. The missing edge from a to a leaf needs a
# common s-clique, necessarily in X outside the t forbidden vertices
# (v is isolated in G[{v} union X]); hence s=4 and t>=3.
# Every 8-vertex graph with <=7 edges has a vertex of degree <=1.
# Append that vertex to all 7-vertex atlas graphs, deduplicating exactly.
buckets = defaultdict(list)
for H in nx.graph_atlas_g():
    if len(H)!=7 or H.number_of_edges()>7:
        continue
    for j in [-1]+(list(range(7)) if H.number_of_edges()<7 else []):
        D=H.copy()
        D.add_node(7)
        if j>=0:
            D.add_edge(7,j)
        key=tuple(sorted(d for _,d in D.degree()))
        if not any(nx.is_isomorphic(D,E) for E in buckets[key]):
            buckets[key].append(D)

def partitions(classes,r):
    groups=[]
    def visit(i):
        if len(groups)+len(classes)-i < r:
            return
        if i==len(classes):
            yield tuple(tuple(g) for g in groups)
            return
        for g in groups:
            g.extend(classes[i])
            yield from visit(i+1)
            del g[-len(classes[i]):]
        if len(groups)<r:
            groups.append(list(classes[i]))
            yield from visit(i+1)
            groups.pop()
    yield from visit(0)

V=set(range(8))
for bucket in buckets.values():
    for D in bucket:
        h=D.number_of_edges()
        for t in (3,4):
            if not 6<=h<=t+3:
                continue
            for T in combinations(range(8),t):
                if not any(all(D.has_edge(i,j) for i,j in combinations(Q,2))
                           for Q in combinations(sorted(V-set(T)),4)):
                    continue
                check(4,D,[(9,j) for j in range(10,14)]+[(x+1,9) for x in T],"star")

        # Different labels require distance <=2 in G[X]: for a missing
        # pair of different labels, B has only s-1 common neighbors.
        far = [(i,j) for i,j in combinations(range(8),2) if not D.has_edge(i,j)
               and not (set(D[i]) & set(D[j]))]
        for t in range(min(7-h,3)+1):
            for T in combinations(range(8),t):
                U=V-set(T)
                if any(D.degree(x)==0 for x in U):
                    continue
                ties=nx.Graph()
                ties.add_nodes_from(U)
                ties.add_edges_from((x,y) for x,y in far if x in U and y in U)
                classes=[sorted(g) for g in nx.connected_components(ties)]
                for r in range(5,len(classes)+1):
                    for groups in partitions(classes,r):
                        check(r-1,D,[(x+1,9+i) for i,g in enumerate(groups) for x in g],"clique")
print("G[X] isomorphism classes with <=7 edges:",sum(map(len,buckets.values())))
print("Delta=8 after common-clique, edge and degree filters (rooted representations):",
      {str(z):dict(c) for z,c in sorted(stats.items())})
```
