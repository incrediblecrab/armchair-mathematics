```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb
import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Solver

# Compute exact cap profiles by enumerating every arm coloring with a black parent.
L = nx.complete_bipartite_graph(3, 3)
L.remove_edge(0, 3)
L.add_edges_from([(0, 6), (3, 6)])
R = nx.disjoint_union(L, L)
R.add_edges_from([(6, 14), (13, 14)])

def profile(g, p):
    assert dict(g.degree())[p] == 2 and all(g.degree(v) == 3 for v in g if v != p)
    out = Counter()
    for mask in range(1 << len(g)):
        c = [(mask >> v) & 1 for v in g]
        if all(sum(c[u] == c[v] for u in g[v]) + (v == p and c[v] == 1) <= 1 for v in g):
            out[c[p], 2*mask.bit_count()-len(g)] += 1
    return out

caps = [(L, 6), (R, 14)]
P = [profile(*cap) for cap in caps]
print("Exact cap counts by (port black, arm weight):", [dict(p) for p in P])
assert P == [Counter({(0,-1):2}), Counter({(0,1):4,(1,-1):4})]

def hub(types):
    g = nx.Graph()
    g.add_node(0)
    for t in types:
        arm, p = caps[t]
        start = len(g)
        g.add_edges_from((u+start, v+start) for u, v in arm.edges())
        g.add_edge(0, start+p)
    assert nx.is_connected(g) and nx.number_of_selfloops(g) == 0 and all(d == 3 for _, d in g.degree())
    return g

for types in combinations_with_replacement(range(2), 3):
    cnt = Counter()
    for a, b, c in product(*(P[t] for t in types)):
        if a[0]+b[0]+c[0] <= 1:
            cnt[1+a[1]+b[1]+c[1]] += P[types[0]][a]*P[types[1]][b]*P[types[2]][c]
    # Check every target imbalance on the actual simple cubic hub, independently
    # of profile composition. Vertex 0 is fixed black without loss of generality.
    g = hub(types)
    n = len(g)
    clauses = [[1]]
    for v in g:
        for u,w in combinations(g[v],2):
            tr = [u+1, v+1, w+1]
            clauses.extend([tr, [-x for x in tr]])
    verified = []
    for d in (-2,0,2):
        card = CardEnc.equals(list(range(1,n+1)), bound=(n+d)//2)
        with Solver(name="g3", bootstrap_with=clauses+card.clauses) as s:
            sat = s.solve()
            assert sat == (d in cnt)
            if sat:
                B = {a-1 for a in s.get_model() if 1 <= a <= n}
                assert 0 in B and 2*len(B)-n == d
                for X in (B, set(g)-B):
                    assert all(len(comp)<=2 for comp in nx.connected_components(g.subgraph(X)))
                verified.append(d)
    print("R caps",sum(types),"order",n,"black-hub D counts",sorted(cnt.items()),"SAT targets",verified)

# Verify the triangle lift at weight -1 symbolically on the interface. Outside
# neighbors may already have 0 or 1 same-color edges elsewhere. A local lift
# must preserve the triangle's weight and not worsen either outside neighbor.
patterns = Counter()
for p,x,y in product(range(2),repeat=3):
    if (p==1)+(p==x)+(p==y)>1:
        continue
    lifts = set()
    for q,a,b in product(range(2),repeat=3):
        if 2*(q+a+b)-3 != 2*p-1:
            continue
        if (x==a)>(x==p) or (y==b)>(y==p):
            continue
        if max((q==1)+(q==a)+(q==b),
               (a==q)+(a==b)+(a==x),
               (b==q)+(b==a)+(b==y)) <= 1:
            lifts.add(q)
    assert lifts
    patterns[p,x,y] = sorted(lifts)
print("Triangle: (old port, outside x, outside y) -> feasible new port colors:",dict(patterns))

# Diamond tips: old port attaches to black inner tip; outer tip sees black
# parent. Thus the old arm sees precisely its original parent color.
for old in (0,1):
    g = nx.Graph([(0,1),(1,2),(1,3),(2,3),(2,4),(3,4),(4,5)])
    c = [old,1,0,0,1,1]
    assert sum(2*z-1 for z in c[1:5]) == 0
    assert all(sum(c[v]==c[u] for u in g[v])<=1 for v in range(1,5))

m = 13894840 + 272091 + 28732 + 1059165 + 83134
assert m == 15337962
print("Order-21 arm types:",m,"unordered triples with repetition:",comb(m+2,3),"hub order:",1+3*21)
```
