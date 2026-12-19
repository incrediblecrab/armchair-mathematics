```python
from pathlib import Path
import pickle
import itertools as it
import networkx as nx
from pysat.solvers import Solver

# Execute the helper directly: the runner's script directory need not be its cwd.
helper = Path("threeport_exp.py")
if helper.is_file():
    exec(compile(helper.read_text(), str(helper), "exec"))
else:
    src = r'''
import itertools as it
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
PER = tuple(it.permutations(range(3)))
RAD = (1,1,2,3)

def norm(g,p):
    m={v:i for i,v in enumerate(sorted(g))}
    return nx.relabel_nodes(g,m), tuple(m[v] for v in p)

def seeds():
    h=nx.petersen_graph()
    p=tuple(sorted(h[0]))
    h.remove_node(0)
    z=[("V",nx.empty_graph(1),(0,0,0)),("P",*norm(h,p))]
    for i,g in enumerate(nx.graph_atlas_g()):
        p=tuple(v for v in sorted(g) if g.degree(v)==2)
        if len(p)==3 and nx.is_connected(g) and all(g.degree(v) in (2,3) for v in g) and g.subgraph(p).number_of_edges():
            z.append((f"A{i}",*norm(g,p)))
    return z

def disjoint(parts):
    g=nx.Graph()
    ps=[]
    for h,p in parts:
        n=len(g)
        g.add_nodes_from(range(n,n+len(h)))
        g.add_edges_from((n+u,n+v) for u,v in h.edges)
        ps.append(tuple(n+v for v in p))
    return g,ps

def compose(parts,orders):
    g,ps=disjoint(parts)
    q=[tuple(p[i] for i in o) for p,o in zip(ps,orders)]
    g.add_edges_from((q[i][1],q[(i+1)%3][0]) for i in range(3))
    return g,tuple(t[2] for t in q)

def close(f,cap,o):
    g,(p,q)=disjoint([f,cap])
    g.add_edges_from((p[i],q[o[i]]) for i in range(3))
    return g

def clauses(g):
    for v in sorted(g):
        x=[4*v+c+1 for c in range(4)]
        yield x
        for a,b in it.combinations(x,2): yield [-a,-b]
        for w,d in nx.single_source_shortest_path_length(g,v,cutoff=3).items():
            if w>v:
                for c,r in enumerate(RAD):
                    if d<=r: yield [-x[c],-(4*w+c+1)]

def witness(g):
    with Solver(name="g4",bootstrap_with=clauses(g)) as s:
        if not s.solve(): return None
        m=set(s.get_model())
    w=tuple(next(c for c in range(4) if 4*v+c+1 in m) for v in range(len(g)))
    for v,ds in nx.all_pairs_shortest_path_length(g,cutoff=3):
        assert all(w[v]!=w[z] or d>RAD[w[v]] for z,d in ds.items() if z!=v)
    return w

def boundary(g,p):
    d=dict(nx.all_pairs_shortest_path_length(g))
    return d,tuple(v for v in sorted(g) if min(d[x][v] for x in p)<=2)

def exact_ball(g,p):
    _,b=boundary(g,p)
    ans=set()
    with Solver(name="g4",bootstrap_with=clauses(g)) as s:
        while s.solve():
            m=set(s.get_model())
            a=bytes(next(c for c in range(4) if 4*v+c+1 in m) for v in b)
            ans.add(a)
            s.add_clause([-(4*v+c+1) for v,c in zip(b,a)])
    return b,ans

def summary(g,p,b,ans):
    d,_=boundary(g,p)
    out=set()
    for a in ans:
        f=dict(zip(b,a))
        out.add(tuple((f[x],min([2]+[d[x][v] for v in b if f[v]==2]),
                            min([3]+[d[x][v] for v in b if f[v]==3])) for x in p))
    return out
'''
    helper.write_text(src)
    exec(compile(src,str(helper),"exec"))

z=seeds()
cap=z[1][1:]
data={}
for name,g,p in z:
    b,words=exact_ball(g,p)
    sig=summary(g,p,b,words)
    data[name]=(b,words,sig)
    sat=[]
    for o in PER:
        h=close((g,p),cap,o)
        assert nx.is_connected(h) and nx.number_of_selfloops(h)==0 and all(d==3 for _,d in h.degree())
        sat.append(witness(h) is not None)
    if name=="V":
        assert nx.is_isomorphic(h,nx.petersen_graph()) and not any(sat)
    if name!="V" and not all(sat):
        print("CANDIDATE",name,p,PER[sat.index(False)],sorted(close((g,p),cap,PER[sat.index(False)]).edges()),flush=True)
    lowwords={tuple(t[0] for t in a) for a in sig if all(t[0]<2 for t in a)}
    print(name,"n",len(g),"ports",p,"adj",g.subgraph(set(p)).number_of_edges(),
          "ball",len(b),"words",len(words),"clearances",len(sig),"low_patterns",len(lowwords),
          "cap_SAT",sum(sat),flush=True)
with open("threeport_seed_rel.pkl","wb") as f:
    pickle.dump(data,f)
print("SEEDS",len(z),"CLOSURES",6*len(z))
```
