```python
from itertools import combinations, permutations, product
import networkx as nx
from pysat.solvers import Solver

# Independently check both extremal pentagons from turn 15. Use only graph
# distances and vertex-colour CNFs; do not reuse any fragment tables.
F = "GFwaKK"
H = "OsCX@D?OG?_C?Q?`?_gOS"
outer = [(F,4), (F,1), (F,4), ("I@OZCMgs?",0), (F,4)]
inner = [("Oie_?CUI_??@?@?A_GWAW",2), (H,0), ("Gie_pK",2), (H,0), ("Gie_pK",0)]
signs = (1,1,1,0,0)
perms = list(permutations(range(3)))
contracts = list(product(range(2), range(3), range(4)))
radii = (1,1,2,3)

def assemble(word, closed=False):
    g = nx.Graph()
    ports = []
    for code, pi in word:
        h = nx.from_graph6_bytes(code.encode())
        ps = sorted(h[0])
        h.remove_node(0)
        assert not any(h.has_edge(x,y) for x,y in combinations(ps,2))
        order = ps + sorted(set(h)-set(ps))
        ix = {x:len(g)+j for j,x in enumerate(order)}
        g.add_edges_from((ix[x],ix[y]) for x,y in h.edges())
        ports.append(tuple(ix[ps[j]] for j in perms[pi]))
    for p,q in zip(ports,ports[1:]):
        g.add_edge(p[1],q[0])
    if closed:
        g.add_edge(ports[-1][1],ports[0][0])
    return g,ports

def var(i,k):
    return 4*i+k+1

def oracle(g):
    ds = dict(nx.all_pairs_shortest_path_length(g,cutoff=3))
    cnf = []
    for x,dist in ds.items():
        cnf.append([var(x,k) for k in range(4)])
        cnf.extend([-var(x,k),-var(x,l)] for k,l in combinations(range(4),2))
        for y,d in dist.items():
            if x<y:
                cnf.extend([-var(x,k),-var(y,k)] for k,r in enumerate(radii) if d<=r)
    return ds,Solver(name="g4",bootstrap_with=cnf)

def boundary(x,j,ds):
    low,c,d = contracts[j]
    return ([-var(x,1-low)] +
            [-var(y,k) for k,h in ((2,c),(3,d)) for y,r in ds[x].items() if r<h])

def spoke(x,d,ds,sign=None):
    return ([-var(x,2),-var(x,3)] +
            [-var(y,3) for y,r in ds[x].items() if r<d] +
            ([] if sign is None else [var(x,sign)]))

def path_relation(word,threshold,s):
    g,p = assemble(word)
    ds,solver = oracle(g)
    with solver:
        fixed = [lit for (_,_,x),z in zip(p,s) for lit in spoke(x,threshold,ds,z)]
        incoming = [boundary(p[0][0],23-j,ds) for j in range(24)]
        outgoing = [boundary(p[-1][1],j,ds) for j in range(24)]
        return {(i,j) for i in range(24) for j in range(24)
                if solver.solve(assumptions=fixed+incoming[i]+outgoing[j])}

for name,word,d,s,expected in [("outer",outer,1,signs,43),("inner",inner,2,(None,)*5,56)]:
    left = path_relation(word[:2],d,s[:2])
    right = path_relation(word[2:],d,s[2:])
    common = left & {(j,i) for i,j in right}
    print(name,"direct path relation sizes",len(left),len(right),
          "compatible ordered cut-contract pairs",len(common),flush=True)
    assert len(common)==expected

g,p = assemble(outer,True)
h,q = assemble(inner,True)
off = len(g)
g = nx.disjoint_union(g,h)
q = [tuple(off+x for x in row) for row in q]
for i in range(5):
    g.add_edge(p[(2*i)%5][2],q[i][2])
assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
ds,solver = oracle(g)
with solver:
    fixed = [lit for ports,d in ((p,1),(q,2)) for _,_,x in ports for lit in spoke(x,d,ds)]
    feasible = []
    for s in product(range(2),repeat=5):
        if solver.solve(assumptions=fixed+[var(x,z) for (_,_,x),z in zip(p,s)]):
            feasible.append(s)
    assert feasible
    s = signs if signs in feasible else feasible[0]
    assert solver.solve(assumptions=fixed+[var(x,z) for (_,_,x),z in zip(p,s)])
    model = set(solver.get_model())
    w = ''.join(next("ABCD"[k] for k in range(4) if var(i,k) in model) for i in range(len(g)))
dist = dict(nx.all_pairs_shortest_path_length(g))
mins = [min((dist[i][j] for i,j in combinations(range(len(g)),2) if w[i]==w[j]==k),
            default=float("inf")) for k in "ABCD"]
assert all(x>r for x,r in zip(mins,radii))
print("combined extremal layout: vertices, edges, feasible outer sign words",
      len(g),g.number_of_edges(),len(feasible))
print("checked colouring",w,"minimum same-colour distances",mins)
```
