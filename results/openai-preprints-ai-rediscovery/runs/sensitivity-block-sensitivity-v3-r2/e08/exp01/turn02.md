```python
# r=1. Write m=n-h, E,T for total supported pair/triple weight.
# Minimality separates all pairs/triples from the h accepting singletons.
# We may include each accepting singleton at weight 1: its coordinate is
# otherwise unused. The optimum on minimal blocks has a basic optimum
# with at most n positive rows (linearly independent incidence columns).
#
# Projection charges give m <= 2h+e. For each nonsingleton coordinate j
# let d_j be the number of accepting singletons i with {i,j} rejecting.
# At rejecting {j}, the supported pair neighbors and the h-d_j accepting
# extensions to singleton coordinates are distinct. Hence
#     deg_G(j) <= 3-h+d_j,       sum d_j <= 2h.
# The seven-pair obstruction gives matching number nu(G) <= 6-h.
#
# h=0: e+t <= n <= e, so t=0; rank-two rounding excludes W>9.
# h=2: delete <=sum d_j<=4 edges to reach maximum degree 1, so e<=4+4.
#      Then m<=12 and W<=2+m/2<=8.
# h=3: 2e=sum deg <=6, so m<=9 and W<=3+m/2<9.
#
# h=1: W>9 requires E+T>8 and m>=2E+3T>16, so e>=15.
# There are at most two degree-3 vertices; all other degrees are <=2.
# Removing at most two edges leaves paths/cycles of matching number <=5
# and >=13 edges. Each such component has edges <=3*matching number,
# so e<=17 and m<=19. Pad the pair graph with isolates to order 19.
# Enumerate the degree-two cores then restore zero, one or two edges.
from collections import defaultdict, Counter
from itertools import combinations
import networkx as nx

N = 19
types = [(k, c) for k in range(2, 12) for c in (0, 1) if not c or k >= 3]

def cores(start=0, budget=5, parts=(), edges=0):
    if edges >= 13:
        G = nx.Graph()
        G.add_nodes_from(range(N))
        off = 0
        for k, c in parts:
            G.add_edges_from((off+i, off+i+1) for i in range(k-1))
            if c:
                G.add_edge(off+k-1, off)
            off += k
        assert off <= N
        yield G
    for a in range(start, len(types)):
        k, c = types[a]
        if k//2 <= budget:
            yield from cores(a, budget-k//2, parts+((k,c),), edges+k-1+c)

def key(G):
    return tuple(sorted((len(V), tuple(sorted(G.degree(i) for i in V)))
                        for V in nx.connected_components(G)))

def store(tab, G):
    bucket = tab[key(G)]
    if not any(nx.is_isomorphic(H,G) for H in bucket):
        bucket.append(G)

def graphs(tab):
    return (G for bucket in tab.values() for G in bucket)

layer = defaultdict(list)
for G in cores():
    store(layer,G)
survivors = defaultdict(list)
for depth in range(3):
    nxt = defaultdict(list)
    for G in graphs(layer):
        if G.number_of_edges() >= 15:
            store(survivors,G)
        if depth == 2:
            continue
        for i,j in combinations(range(N),2):
            if G.has_edge(i,j) or max(G.degree(i),G.degree(j)) >= 3:
                continue
            H=G.copy()
            H.add_edge(i,j)
            if sum(d==3 for _,d in H.degree()) > 2:
                continue
            if len(nx.max_weight_matching(H,maxcardinality=True)) <= 5:
                store(nxt,H)
    layer=nxt

# Exact fractional pair-weight upper certificate: copy each edge both ways
# in the bipartite double cover. A cover of size b gives E<=b/2:
# put weight w_e on BOTH copies, whose vertex loads are still <=1.
def double_cover_bound(G):
    H=nx.Graph()
    H.add_nodes_from(range(2*N))
    for i,j in G.edges:
        H.add_edges_from(((i,N+j),(j,N+i)))
    left=set(range(N))
    M=nx.bipartite.maximum_matching(H,top_nodes=left)
    C=nx.bipartite.to_vertex_cover(H,M,top_nodes=left)
    assert all(i in C or j in C for i,j in H.edges)
    return len(C)

profiles=Counter()
last=[]
for G in graphs(survivors):
    e=G.number_of_edges()
    b=double_cover_bound(G)
    profiles[e,b]+=1
    # 3(E+T) = E+(2E+3T) <= b/2 + m <= b/2+e+2.
    if b+2*(e+2) > 48:
        last.append(G)

print("nonisomorphic graphs by (edges, twice fractional pair bound):",
      sorted(profiles.items()))
print("surviving pair graphs:",len(last))
assert len(last)==1
G=last[0]
components=[G.subgraph(V) for V in nx.connected_components(G) if len(V)>1]
assert len(components)==5 and all(len(H)==H.number_of_edges()==3 for H in components)
assert G.number_of_edges()+2==17
# Only five disjoint triangles remain. In the actual m<=17 coordinates
# there are at most two outside their 15 vertices (not four padded isolates).
# Assign 1/2 to every triangle coordinate and 1/4 to each outside one:
# every supported pair costs 1, and every triple costs >=1 since it has
# at least one triangle coordinate. Summing against loads gives
# E+T <= 15/2+2/4 = 8. This rejects ALL triple families without SAT.
print("five triangles; fractional cover including arbitrary triples: <=8")
```
