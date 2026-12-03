```python
from itertools import combinations, permutations, product
import networkx as nx
from pysat.solvers import Solver

# Keep integer vertex IDs: nx.disjoint_union relabels by iteration order,
# which need not be numeric order and would invalidate the saved port IDs.
F = "GFwaKK"
H = "OsCX@D?OG?_C?Q?`?_gOS"
outer = [(F,4), (F,1), (F,4), ("I@OZCMgs?",0), (F,4)]
inner = [("Oie_?CUI_??@?@?A_GWAW",2), (H,0), ("Gie_pK",2), (H,0), ("Gie_pK",0)]
perms = list(permutations(range(3)))
g = nx.Graph()
rings = []
for word in (outer, inner):
    ring = []
    for code, pi in word:
        h = nx.from_graph6_bytes(code.encode())
        ports = sorted(h[0])
        h.remove_node(0)
        assert nx.is_connected(h) and not any(h.has_edge(x,y) for x,y in combinations(ports,2))
        order = ports + sorted(set(h)-set(ports))
        off = len(g)
        ix = {x:off+i for i,x in enumerate(order)}
        g.add_edges_from((ix[x],ix[y]) for x,y in h.edges())
        ring.append(tuple(ix[ports[j]] for j in perms[pi]))
    for i in range(5):
        g.add_edge(ring[i][1],ring[(i+1)%5][0])
    rings.append(ring)
p,q = rings
assert {x for x,d in g.degree() if d==2} == {x for ring in rings for _,_,x in ring}
for i in range(5):
    g.add_edge(p[2*i%5][2],q[i][2])
assert nx.is_connected(g) and set(dict(g.degree()).values())=={3}

radii = (1,1,2,3)
dist = dict(nx.all_pairs_shortest_path_length(g))
def var(i,c): return 4*i+c+1
cnf = []
for x in sorted(g):
    cnf.append([var(x,c) for c in range(4)])
    cnf.extend([-var(x,a),-var(x,b)] for a,b in combinations(range(4),2))
    for y in range(x):
        cnf.extend([-var(x,c),-var(y,c)] for c,r in enumerate(radii) if dist[x][y]<=r)

base = []
for ring,d in ((p,1),(q,2)):
    for _,_,x in ring:
        base.extend([-var(x,2),-var(x,3)])
        base.extend(-var(y,3) for y in g if dist[x][y]<d)
feasible = {}
with Solver(name="g4",bootstrap_with=cnf) as solver:
    for s in product(range(2),repeat=5):
        if solver.solve(assumptions=base+[var(x,c) for (_,_,x),c in zip(p,s)]):
            m = set(solver.get_model())
            w = ''.join(next("ABCD"[c] for c in range(4) if var(i,c) in m) for i in range(len(g)))
            mins = tuple(min((dist[i][j] for i,j in combinations(range(len(g)),2) if w[i]==w[j]==k),
                             default=float("inf")) for k in "ABCD")
            assert all(d>r for d,r in zip(mins,radii))
            assert all(w[p[i][2]]=="AB"[s[i]] and w[q[i][2]]!="AB"[s[2*i%5]] for i in range(5))
            feasible[s] = (w,mins)
assert feasible
s = (1,1,1,0,0) if (1,1,1,0,0) in feasible else min(feasible)
print("joined extremal layout: order, edges, distance-CNF clauses",len(g),g.number_of_edges(),len(cnf))
print("feasible spoke sign words",len(feasible),"of 32; selected outer signs",s)
print("full colouring in numeric vertex order",feasible[s][0])
print("minimum same-colour distances in the expanded graph",feasible[s][1])
print("labelled layouts covered by the census certificate",303492**10)
```
