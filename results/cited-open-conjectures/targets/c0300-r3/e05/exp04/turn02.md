```python
from collections import Counter
from fractions import Fraction
import networkx as nx

C = nx.Graph()
for i in range(8):
    C.add_edges_from([(i,(i+1)%8), (i,8+i), (8+i,8+(i+2)%8)])
ok, emb = nx.check_planarity(C)
assert ok

def after(u,v):
    a = list(emb.neighbors_cw_order(u))
    k = a.index(v)
    return a[k+1:] + a[:k]

# A 5-cycle using xy is precisely a length-two path on one side
# between its x-port and its y-port, together with the three new edges.
rim, common = {}, {}
for u,v in C.edges():
    e = tuple(sorted((u,v)))
    r = rim[e] = after(u,v) + after(v,u)
    common[e] = [bool((set(C[r[i]]) & set(C[r[(i+1)%4]])) - {u,v}) for i in range(4)]
print("consecutive pairs with a common surviving neighbor, by representative:",
      {e:sum(common[e]) for e in [(0,1),(0,8),(8,10)]})
counts = Counter()
for e in rim:
    for f in rim:
        for i in range(4):
            for j in range(4):
                # Exactly two cyclic matchings send the chosen left pair to the right pair.
                counts[common[e][i] + common[f][j]] += 2
print("labeled descriptions by number of sides forcing a 5-cycle:", sorted(counts.items()))
assert sum(counts.values()) == 18432

# Convert the extremal trace coupling to a directly checkable uniform sample.
L,R = (2,8,7,9), (12,14,0,2)
G = C.subgraph(set(C)-{0,1}).copy()
G.update(nx.relabel_nodes(C.subgraph(set(C)-{8,10}), lambda i:16+i))
for k,(a,b) in enumerate(zip(L,R)):
    if k < 2:
        G.add_edges_from([(a,32+k),(32+k,16+b)])
    else:
        G.add_edge(a,16+b)
G.add_edge(32,33)
cycle = [32,2,10,8,33]
assert all(G.has_edge(cycle[i-1],cycle[i]) for i in range(5))
assert len(G)==30 and nx.is_connected(G) and nx.check_planarity(G)[0]
assert set(dict(G.degree()).values())=={3} and not any(nx.triangles(G).values())
pairs = [(9288,8789), (35920,38949), (52256,51221), (39236,16554),
         (4520,8784), (25236,12936), (25236,38978), (5032,16554)]
old = set(G)-{32,33}
atoms = []
events = Counter()
for s,t in pairs:
    J = {i for i in range(16) if s>>i&1} | {16+i for i in range(16) if t>>i&1}
    assert J <= old and not G.subgraph(J).number_of_edges()
    allowed = [v for v in [32,33] if J.isdisjoint(G[v])]
    events[tuple(allowed)] += 1
    choices = (allowed or [None])
    for v in choices:
        I = J if v is None else J|{v}
        assert not G.subgraph(I).number_of_edges()
        atoms.append((I, Fraction(1,8*len(choices))))
assert sum(p for I,p in atoms)==1
p = {v:sum(a for I,a in atoms if v in I) for v in G}
print("eight old atoms: eligibility multiplicities", dict(events))
print("old marginal histogram", {str(a):n for a,n in Counter(p[v] for v in old).items()},
      "new marginals", str(p[32]),str(p[33]))
assert min(p[v] for v in old)>=Fraction(3,8)
assert p[32]==p[33]==Fraction(7,16)
assert sum(p[v] for v in cycle)==2
```
