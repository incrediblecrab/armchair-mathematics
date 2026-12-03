```python
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

# A 14-vertex core for which the length-three extension can work only
# at the upper allowed threshold. Vertices 6,...,13 form a cube minus 6--7.
E = [(0,2),(0,3),(1,2),(1,3),(2,4),(3,5),(4,5),(4,6),(5,7)]
E += [(6+i,6+(i^d)) for i in range(8) for d in (1,2,4)
      if i < (i^d) and (i,i^d) != (0,1)]
P = nx.Graph()
P.add_nodes_from(range(14))
P.add_edges_from(E)
C = P.copy()
C.add_edge(0,1)
assert all(d == 3 for _,d in C.degree()) and nx.check_planarity(C)[0]
assert nx.check_planarity(P)[0] and not any(nx.triangles(P).values())

def independent_masks(G):
    masks = [0]
    for v in range(len(G)):
        N = sum(1 << j for j in G[v])
        masks += [m | (1 << v) for m in masks if not m & N]
    return masks

def check(G, T):
    S = set(independent_masks(G))
    assert len(T) == 8 and all(m in S for m in T)
    assert all(sum((m >> v) & 1 for m in T) == 3 for v in G)

def overlap(T):
    return sum((m & 3) == 3 for m in T)

A = independent_masks(P)
# Exact dual lower bound: 1[both ports in I] >= |I intersect {0,...,5}| - 2.
gap = lambda m: int((m & 3) == 3) + 2 - (m & 63).bit_count()
assert min(map(gap,A)) == 0
print("core graph6:", nx.to_graph6_bytes(C,header=False).strip().decode(),
      "delete (0,1); independent sets in patch:",len(A),
      "minimum pointwise dual slack:",min(map(gap,A)),flush=True)

def var(v,k): return 1+8*v+k
with Solver(name="minicard") as s:
    for v in P:
        colors = [var(v,k) for k in range(8)]
        s.add_atmost(colors,3)
        s.add_atmost([-c for c in colors],5)
    for u,v in E:
        for k in range(8): s.add_clause([-var(u,k),-var(v,k)])
    for v,mask in ((0,7),(1,11)):
        for k in range(8):
            s.add_clause([var(v,k) if mask & (1<<k) else -var(v,k)])
    assert s.solve()
    pos = set(s.get_model())
    T = [sum(1<<v for v in P if var(v,k) in pos) for k in range(8)]
check(P,T)
assert overlap(T) == 2
# The two poles have identical neighborhoods. Copying pole 0 onto pole 1
# attains the trivial upper bound 3/8 without changing any other marginal.
U = [(m & ~2) | ((m & 1)<<1) for m in T]
check(P,U)
assert overlap(U) == 3
print("Exact interval [1/4,3/8]; endpoint tickets in hex:",
      [format(m,"x") for m in T], [format(m,"x") for m in U],flush=True)

for path in ([0,14,1],[0,14,15,1]):
    G = P.copy()
    nx.add_path(G,path)
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    assert max(dict(G.degree()).values()) <= 3
    if len(path)==3:
        available = [i for i,m in enumerate(T) if not m&3]
        chosen = set(available[:3])
        V = [m | ((i in chosen)<<14) for i,m in enumerate(T)]
    else:
        left = [i for i,m in enumerate(T) if not m&1]
        right = [i for i,m in enumerate(T) if not m&2]
        L,R = next((set(l),set(r)) for l in combinations(left,3)
                   for r in combinations(right,3) if set(l).isdisjoint(r))
        V = [m | ((i in L)<<14) | ((i in R)<<15) for i,m in enumerate(T)]
    check(G,V)
    B = independent_masks(G)
    print("path length",len(path)-1,"n",len(G),"independent sets",len(B),
          "alpha",max(m.bit_count() for m in B),"tickets in hex",
          [format(m,"x") for m in V],flush=True)
    if len(path)==4:
        support = 63 | (1<<14) | (1<<15)
        alpha_w = max((m & support).bit_count() for m in B)
        assert alpha_w == 3 and support.bit_count() == 8
        print("indicator weights on 0,1,2,3,4,5,14,15: 8*alpha_w =",
              8*alpha_w,"= 3*w(V); exact chi_f = 8/3",flush=True)
```
