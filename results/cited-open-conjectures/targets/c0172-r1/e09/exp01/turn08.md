```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
import networkx as nx
from pysat.solvers import Minisat22

# Test the same cluster obstruction without assuming that H=G[U] is
# a disk: H may be a tree, have cut vertices, or surround marked faces.
# Delete all spokes except up to 3-d selected exterior spokes at each
# vertex of internal degree d=1,2. At a leaf, join its two selected tips
# on the side away from its sole private edge. The additions are planar.
# Contract connected H to a hub and four-color. Selected tips now use
# colors 0,1,2 and each selected leaf pair has different colors. Missing
# tips can be completed by dummy colors for this sufficient test.
@lru_cache(None)
def profiles(k):
    if k==0:
        return ((),)
    return tuple(w+(c,) for w in profiles(k-1)
                 for c in range(min(3,max(w,default=-1)+2)))

def run(G):
    G = nx.convert_node_labels_to_integers(G)
    n = len(G)
    N = [tuple(G[v]) for v in range(n)]
    ports = [v for v in range(n) if len(N[v])<3]
    assert all(len(N[v]) in (1,2) for v in ports)
    x = lambda v,c: 1+4*v+c
    C = []
    for v,ns in enumerate(N):
        C.append([x(v,c) for c in range(4)])
        C.extend([-x(v,a),-x(v,b)] for a,b in combinations(range(4),2))
        d = min(3,len(ns))
        if d>=2:
            C.extend([x(u,c) for u in ns for c in range(4) if c not in S]
                     for S in combinations(range(4),d-1))
    # A model gives, jointly for all ports, a box of exterior profiles:
    # at degree two the label is the color of the selected tip; at a
    # leaf it is the third public color missing from the selected pair.
    W = profiles(len(ports))
    bit = [[0]*3 for _ in ports]
    for j,w in enumerate(W):
        for i,c in enumerate(w):
            bit[i][c] |= 1<<j
    allw = (1<<len(W))-1
    pending = allw
    bad,proofs = 0,0
    with Minisat22(bootstrap_with=C) as s:
        while pending:
            j = (pending&-pending).bit_length()-1
            L = []
            for v,t in zip(ports,W[j]):
                forbidden = (t,) if len(N[v])==2 else tuple({0,1,2}-{t})
                L.append([-x(u,c) for c in forbidden for u in N[v]])
            if s.solve(assumptions=list(dict.fromkeys(l for ls in L for l in ls))):
                proofs += 1
                pos = set(s.get_model())
                col = tuple(next(c for c in range(4) if x(v,c) in pos) for v in range(n))
                assert all(len({col[u] for u in ns})>=min(3,len(ns)) for ns in N)
                mask = allw
                for i,v in enumerate(ports):
                    seen = {col[u] for u in N[v]}
                    allowed = (set(range(3))-seen if len(N[v])==2 else
                               {t for t in range(3) if not seen&({0,1,2}-{t})})
                    mask &= sum(bit[i][t] for t in allowed)
            else:
                core = set(s.get_core() or [])
                # Keep any collection of port assignments that includes
                # every failed assumption literal. Releasing other ports
                # cannot restore satisfiability within this box.
                mask = allw
                left = core.copy()
                for i,ls in enumerate(L):
                    if left.intersection(ls):
                        mask &= bit[i][W[j][i]]
                        left.difference_update(ls)
                assert not left
                bad |= mask
            assert mask>>j&1
            pending &= ~mask
    return len(W),bad.bit_count(),proofs,(ports,W[(bad&-bad).bit_length()-1]) if bad else None

grp = {}
atlas = [G for G in nx.graph_atlas_g() if 2<=len(G)<=7 and nx.is_connected(G)
         and nx.check_planarity(G)[0]]
trees = [G for n in range(8,11) for G in nx.nonisomorphic_trees(n)]
examples,bykind = {},{}
for G in atlas+trees:
    n,e = len(G),G.number_of_edges()
    kind = ("tree" if e==n-1 else "one_cycle" if e==n else
            "multi_cycle_cut" if list(nx.articulation_points(G)) else "multi_cycle_2connected")
    size,bad,models,ex = run(G)
    st = Counter(cores=1,profiles=size,rejected_profiles=bad,universal=int(not bad),
                 nonuniversal=int(bool(bad)),sat_boxes=models)
    grp.setdefault(n,Counter()).update(st)
    bykind.setdefault(kind,Counter()).update(st)
    if ex and kind not in examples:
        examples[kind] = dict(n=n,edges=sorted(G.edges()),ports=ex[0],bad_labels=ex[1],
                              bad_count=bad,total_profiles=size)
for k,z in grp.items():
    print("ORDER",k,dict(z))
for k,z in bykind.items():
    print("KIND",k,dict(z))
print("MINIMUM_FAILED_SUFFICIENT_TESTS",examples)
```
