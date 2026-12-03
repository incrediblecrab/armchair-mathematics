```python
from pathlib import Path
src = r'''
import itertools as it
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

PER = tuple(it.permutations(range(3)))
RAD = (1,1,2,3)

def norm(g, p):
    m = {v:i for i,v in enumerate(sorted(g))}
    return nx.relabel_nodes(g,m), tuple(m[v] for v in p)

def seeds():
    p = nx.petersen_graph()
    ports = sorted(p[0])
    p.remove_node(0)
    out = [('V', nx.empty_graph(1), (0,0,0)), ('P', *norm(p,ports))]
    for i,g in enumerate(nx.graph_atlas_g()):
        if not len(g) or not nx.is_connected(g):
            continue
        p = tuple(v for v in sorted(g) if g.degree(v)==2)
        if len(p)==3 and all(g.degree(v) in (2,3) for v in g) and g.subgraph(p).number_of_edges():
            out.append((f'A{i}', *norm(g,p)))
    return out

def disjoint(parts):
    g = nx.Graph()
    ps = []
    for h,p in parts:
        n = len(g)
        g.add_nodes_from(range(n,n+len(h)))
        g.add_edges_from((n+u,n+v) for u,v in h.edges)
        ps.append(tuple(n+v for v in p))
    return g,ps

def compose(parts, orders):
    g, ps = disjoint(parts)
    q = [tuple(p[i] for i in o) for p,o in zip(ps,orders)]
    g.add_edges_from((q[i][1],q[(i+1)%3][0]) for i in range(3))
    return g,tuple(t[2] for t in q)

def close(f,cap,o):
    g,(p,q) = disjoint([f,cap])
    g.add_edges_from((p[i],q[o[i]]) for i in range(3))
    return g

def clauses(g):
    def x(v,c): return 4*v+c+1
    for v in sorted(g):
        yield [x(v,c) for c in range(4)]
        for a,b in it.combinations(range(4),2):
            yield [-x(v,a),-x(v,b)]
        for w,d in nx.single_source_shortest_path_length(g,v,cutoff=3).items():
            if w<=v: continue
            for c,r in enumerate(RAD):
                if d<=r: yield [-x(v,c),-x(w,c)]

def witness(g):
    with Solver(name='g4',bootstrap_with=clauses(g)) as s:
        if not s.solve(): return None
        m=set(s.get_model())
    w=tuple(next(c for c in range(4) if 4*v+c+1 in m) for v in range(len(g)))
    for c,r in enumerate(RAD):
        for v in g:
            if w[v]==c:
                assert all(w[z]!=c for z,d in nx.single_source_shortest_path_length(g,v,cutoff=r).items() if d)
    return w

def boundary(g,p):
    d=dict(nx.all_pairs_shortest_path_length(g))
    b=tuple(v for v in sorted(g) if min(d[x][v] for x in p)<=2)
    return d,b

def exact_ball(g,p):
    d,b=boundary(g,p)
    ans=set()
    with Solver(name='g4',bootstrap_with=clauses(g)) as s:
        while s.solve():
            m=set(s.get_model())
            a=tuple(next(c for c in range(4) if 4*v+c+1 in m) for v in b)
            ans.add(bytes(a))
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
Path('threeport_exp.py').write_text(src)
from threeport_exp import *
import pickle
z=seeds()
cap=z[1][1:]
data={}
for name,g,p in z:
    b,words=exact_ball(g,p)
    sig=summary(g,p,b,words)
    data[name]=(b,words,sig)
    ans=[witness(close((g,p),cap,o)) is not None for o in PER]
    if name=='V':
        assert nx.is_isomorphic(close((g,p),cap,PER[0]),nx.petersen_graph()) and not any(ans)
    print(name,'n',len(g),'ports',p,'port_edges',g.subgraph(p).number_of_edges(),
          'ball_words',len(words),'clearance_words',len(sig),'cap_SAT',sum(ans))
with open('threeport_seed_rel.pkl','wb') as f: pickle.dump(data,f)
```
