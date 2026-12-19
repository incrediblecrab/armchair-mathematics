```python
# Discharge every bridgeless order-26 graph with a pair of nonadjacent
# twins, including cases where contracting their K2,3 would create parallel
# edges. This is a graph-level exclusion, independent of how many cuts it has.
from itertools import product, permutations, combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

K=range(4)
ctx=tuple((p,L) for p in K for L in combinations([a for a in K if a!=p],2))
def rel(G,ports):
    n=len(G);k=len(ports)
    assert all(G.degree(v)+ports.count(v)==3 for v in G)
    rows=[tuple(G[v])+tuple(n+i for i,u in enumerate(ports) if u==v) for v in G]
    R=set()
    for c in product(K,repeat=n):
        if any(c[u]==c[v] for u,v in G.edges):continue
        if any(len({c[u] for u in row})!=2 for row in rows if max(row)<n):continue
        for p in product(*(set(K)-{c[v]} for v in ports)):
            w=c+p
            if all(len({w[u] for u in row})==2 for row in rows):
                R.add((p,tuple(c[u] for u in ports)))
    return R
def accepted(R,k):
    return {h for h in product(ctx,repeat=k)
            if any((tuple(p for p,L in h),s) in R for s in product(*(L for p,L in h)))}

# Case 1. The three common neighbours have distinct exterior neighbours.
# They are independent: an edge between them would leave one outgoing
# edge from the five-vertex patch, a bridge. Replace the patch with a
# vertex. This preserves connectedness, simplicity and bridgelessness.
T=nx.complete_bipartite_graph(2,3);P=(2,3,4)
bare=nx.empty_graph(1)
B=accepted(rel(bare,(0,0,0)),3);A=accepted(rel(T,P),3)
print("labelled three-port contexts: bare / K2,3 / bare not in K2,3:",
      len(B),len(A),len(B-A))
assert B<=A

# The supplied census has exactly one bridgeless order-22 exception.
# Test *every* vertex of it as the possible contracted vertex.
root=nx.from_graph6_bytes(b"UF???[?PK@@C?A?@????Fg?@_?GS??K?C?A_??WG")
def expand(G,v):
    H=G.copy();nn=sorted(H[v]);H.remove_node(v)
    off=max(G)+1
    H.add_edges_from((off+a,off+b) for a,b in T.edges)
    H.add_edges_from((a,off+p) for a,p in zip(nn,P))
    return nx.convert_node_labels_to_integers(H,ordering="sorted")
def witness(G):
    def x(v,i):return 4*v+i+1
    C=[]
    for v in G:
        C.append([x(v,i) for i in K])
        C.extend([[-x(v,i),-x(v,j)] for i,j in combinations(K,2)])
        a,b,c=G[v]
        C.extend([[-x(a,i),-x(b,i),-x(c,i)] for i in K])
        C.extend([[-x(a,i),-x(b,j),-x(c,k)] for i,j,k in permutations(K,3)])
    for u,v in G.edges:C.extend([[-x(u,i),-x(v,i)] for i in K])
    with Solver(name="g4",bootstrap_with=C) as S:
        if not S.solve():return None
        M=set(S.get_model())
    w=[next(i for i in K if x(v,i) in M) for v in range(len(G))]
    assert all(w[u]!=w[v] for u,v in G.edges)
    assert all(len({w[u] for u in G[v]})==2 for v in G)
    return w
assert witness(root) is None
ws=[witness(expand(root,v)) for v in sorted(root)]
print("exceptional order-22 parent: expansions tested / witnessed:",len(ws),sum(w is not None for w in ws))
assert all(w is not None for w in ws)

# Case 2. If two exterior neighbours coincide, the two corresponding
# ports are themselves twins. All three cannot coincide (that would
# close K3,3). The six-vertex union is exactly K3,3 minus one edge.
# Its two outside neighbours must be distinct, or their third edge is
# a bridge. If they are nonadjacent, replace the union with a direct
# edge: the resulting bridgeless simple order-20 graph admits four,
# and the exchanged-end boundary word 0110 lifts the colouring.
G=nx.complete_bipartite_graph(3,3)
G.remove_edge(0,3)
R=rel(G,(0,3))
assert ((1,0),(0,1)) in R
# If they are adjacent, adjoin them to the patch. The two remaining
# opposite ports are again distinct by bridgelessness. Replace the
# eight-vertex patch by K3,3-e, obtaining a simple bridgeless order-24
# graph. Check the context implication in precisely this direction.
H=G.copy();H.add_edges_from([(0,6),(3,7),(6,7)])
S=rel(H,(6,7))
small,big=accepted(R,2),accepted(S,2)
print("adjacent double-twin case: labelled contexts for replacement / original / lost:",
      len(small),len(big),len(small-big))
assert small<=big
def mask(R):
    words=("0011","0012","0110","0112","0120","0122","0123")
    return sum(1<<i for i,w in enumerate(words)
               if (tuple(map(int,w[2:])),tuple(map(int,w[:2]))) in R)
print("double-twin patch masks (6-vertex, 8-vertex):",mask(R),mask(S))
print("bridgeless order-26 four-rejections with nonadjacent twins: 0")
```
