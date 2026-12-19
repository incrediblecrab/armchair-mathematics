```python
import itertools
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

# Check whether the four-colour upper bound is sharp inside the tested
# family, including a mixed substitution using the order-19 shore.
base = nx.Graph()
for i in range(7):
    base.add_edges_from([(i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)])

cap = nx.complete_bipartite_graph(3,3)
cap.remove_edge(0,3)
cap.add_edges_from([(0,6),(6,3)])
hist = Counter()
for t in itertools.product(range(3), repeat=7):
    if all(t[a] != t[b] for a,b in cap.edges):
        hist[sum(len({t[u] for u in cap[v]}) == 2 for v in range(6))] += 1
assert hist[6] == 0
print("cap: among 3^7 assignments, proper",sum(hist.values()),
      "histogram by number of satisfied fixed neighbourhoods",sorted(hist.items()),
      "all six satisfied",hist[6])

s11 = cap.copy()
s11.add_edges_from([(6,7),(7,8),(8,9),(9,10),(10,7)])
p11 = (8,9,10)
parent = s11.copy()
parent.add_edges_from((11,p) for p in p11)
assert nx.is_connected(parent) and all(d==3 for _,d in parent.degree)
s19 = nx.from_graph6_bytes(b"RwDW@?A?o?@??A?B?K?@`?@_?BGCO?")
p19 = (0,3,18)
for g,p in [(s11,p11),(s19,p19)]:
    assert nx.is_connected(g) and set(p)=={v for v,d in g.degree if d==2}
    assert all(g.degree(v)==3 for v in g if v not in p)

def expand(chosen):
    g=nx.Graph()
    ends={}
    local={}
    for v in range(14):
        n=len(g)
        if v in chosen:
            s,p=chosen[v]
            local[v]={u:n+i for i,u in enumerate(sorted(s))}
            g=nx.compose(g,nx.relabel_nodes(s,local[v]))
            ps=[local[v][u] for u in p]
        else:
            g.add_node(n)
            ps=[n]*3
        for u,i in zip(sorted(base[v]),ps):ends[v,u]=i
    g.add_edges_from((ends[u,v],ends[v,u]) for u,v in base.edges)
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree)
    return g,local

def four(g):
    x=lambda v,c:1+4*v+c
    clauses=[]
    for v in g:
        clauses.append([x(v,c) for c in range(4)])
        clauses.extend([-x(v,a),-x(v,b)] for a,b in itertools.combinations(range(4),2))
    for u,v in g.edges:
        clauses.extend([-x(u,c),-x(v,c)] for c in range(4))
    for v in g:
        a,b,d=sorted(g[v])
        for i,j,k in itertools.product(range(4),repeat=3):
            if len({i,j,k})!=2:
                clauses.append([-x(a,i),-x(b,j),-x(d,k)])
    with Solver(name="g4",bootstrap_with=clauses) as s:
        assert s.solve()
        m={i for i in s.get_model() if i>0}
    t=[next(c for c in range(4) if x(v,c) in m) for v in range(len(g))]
    assert all(t[u]!=t[v] for u,v in g.edges)
    assert all(len({t[u] for u in g[v]})==2 for v in g)
    return "".join(map(str,t))

for chosen in ({0:(s11,p11)}, {0:(s19,p19),7:(s11,p11)}):
    g,local=expand(chosen)
    z=next(v for v,(_,p) in chosen.items() if p==p11)
    assert all(set(g[local[z][v]])=={local[z][u] for u in cap[v]} for v in range(6))
    print("sites",[(v,len(s)) for v,(s,p) in chosen.items()],"order",len(g),
          "minimum 4; vertex witness",four(g),
          "graph6",nx.to_graph6_bytes(g,header=False).strip().decode())
```
