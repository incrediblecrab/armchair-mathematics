```python
from pathlib import Path
from tempfile import mkstemp
import os

source = r'''
import itertools as it
import random
from collections import Counter, defaultdict
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool, WCNF
from pysat.examples.rc2 import RC2

def edge(a,b):
    return (a,b) if a<b else (b,a)

def signature(g):
    return tuple(sorted((g.degree(v),tuple(sorted(g.degree(u) for u in g[v]))) for v in g))

def expand(spheres):
    buckets=defaultdict(list)
    for g in spheres:
        ok,emb=nx.check_planarity(g)
        assert ok
        for v in g:
            ring=list(emb.neighbors_cw_order(v))
            for i,j in it.combinations(range(len(ring)),2):
                if min(j-i,len(ring)-(j-i))<2:
                    continue
                h=g.copy()
                w=len(g)
                for u in ring[i+1:j]:
                    h.remove_edge(v,u)
                    h.add_edge(w,u)
                h.add_edges_from([(w,v),(w,ring[i]),(w,ring[j])])
                bucket=buckets[signature(h)]
                if not any(nx.is_isomorphic(h,q) for q in bucket):
                    bucket.append(h)
    return [h for bucket in buckets.values() for h in bucket]

def disk(g,p):
    ok,emb=nx.check_planarity(g)
    assert ok
    boundary=list(emb.neighbors_cw_order(p))
    lab={v:i for i,v in enumerate(sorted(set(g)-{p}))}
    h=nx.relabel_nodes(g.subgraph(lab),lab,copy=True)
    b=[lab[v] for v in boundary]
    assert h.subgraph(b).number_of_edges()==len(b)
    triangles=sum(nx.triangles(h).values())//3
    assert triangles==h.number_of_edges()-len(h)+1
    return h,b

def cover(g,b):
    bd={edge(x,y) for x,y in zip(b,b[1:]+b[:1])}
    ids={e:i+1 for i,e in enumerate(sorted({edge(x,y) for x,y in g.edges}-bd))}
    clauses=[[ids[edge(v,u)] for u in g[v] if edge(v,u) in ids] for v in g]
    for v in g:
        for x,y in it.combinations(g[v],2):
            a,c=edge(v,x),edge(v,y)
            if a in ids and c in ids and g.has_edge(x,y):
                clauses.append([-ids[a],-ids[c]])
    with Solver(name='g4',bootstrap_with=clauses) as s:
        return s.solve()

def deficit(g,c):
    return sum(max(0,min(3,g.degree(v))-len({c[u] for u in g[v]})) for v in g)

def unrestricted(g):
    pool=IDPool()
    f=WCNF()
    X=lambda v,c:pool.id(('col',v,c))
    for v in g:
        f.append([X(v,c) for c in range(4)])
        for c,d in it.combinations(range(4),2):
            f.append([-X(v,c),-X(v,d)])
    for v in g:
        for j in range(1,min(3,g.degree(v))+1):
            t=pool.id(('threshold',v,j))
            for small in it.combinations(range(4),j-1):
                f.append([-t]+[X(u,c) for u in g[v] for c in range(4) if c not in small])
            f.append([t],weight=1)
    with RC2(f) as opt:
        m=set(opt.compute())
        c=[next(i for i in range(4) if X(v,i) in m) for v in range(len(g))]
        assert opt.cost==deficit(g,c)
        return opt.cost,c

def witness(g,seed=0):
    rng=random.Random(seed)
    pool=IDPool()
    clauses=[]
    opts={}
    eid={}
    for v in sorted(g):
        row=[]
        for t in it.combinations(sorted(g[v]),min(3,g.degree(v))):
            a=pool.id(('choice',v,t))
            pairs=tuple(it.combinations(t,2))
            row.append((a,t,pairs))
            for e in pairs:
                if e not in eid:
                    eid[e]=pool.id(('edge',e))
                clauses.append([-a,eid[e]])
        ids=[a for a,t,es in row]
        clauses.append(ids)
        if len(ids)>1:
            clauses.extend(CardEnc.atmost(ids,1,vpool=pool,encoding=EncType.seqcounter).clauses)
        opts[v]=row
    def phases():
        used=set()
        pref=[]
        for v in sorted(g,key=lambda v:(len(opts[v]),rng.random())):
            a,t,es=min(opts[v],key=lambda o:(
                sum(e not in used for e in o[2]),
                sum(not g.has_edge(*e) for e in o[2]),rng.random()))
            pref.append(a)
            used.update(es)
        return pref
    cuts=0
    with Solver(name='g4',bootstrap_with=clauses) as s:
        while True:
            if cuts%12==0:
                pref=phases()
                s.set_phases(pref)
                if not s.solve(assumptions=pref):
                    if not s.solve():
                        return None,cuts
            elif not s.solve():
                return None,cuts
            model=set(s.get_model())
            W=[next(t for a,t,es in opts[v] if a in model) for v in range(len(g))]
            H=nx.Graph()
            H.add_nodes_from(g)
            for v,t in enumerate(W):
                assert set(t)<=set(g[v]) and len(t)==min(3,g.degree(v))
                H.add_edges_from(it.combinations(t,2))
            if nx.check_planarity(H)[0]:
                return W,cuts
            K=nx.algorithms.planarity.get_counterexample(H)
            s.add_clause([-eid[edge(x,y)] for x,y in K.edges])
            cuts+=1

def detail(g,b,W):
    return dict(boundary=b,edges=sorted(edge(x,y) for x,y in g.edges),witness=W)
'''
fd, name = mkstemp(prefix="disk_witness_", suffix=".py", dir=".")
with os.fdopen(fd,"w") as f:
    f.write(source)
print("Reusable module:",Path(name).name,flush=True)
exec(compile(source,name,"exec"))

def first_run():
    spheres=[nx.octahedral_graph()]
    for n in range(5,11):
        counts=Counter()
        example=None
        for g in spheres:
            for p in sorted(g):
                h,b=disk(g,p)
                counts['raw_poles']+=1
                if cover(h,b):
                    continue
                counts['no_cover']+=1
                W,k=witness(h)
                counts['cuts']+=k
                counts['max_cuts']=max(counts['max_cuts'],k)
                if W is None:
                    print("WITNESS UNSAT",n,"cuts",k,detail(h,b,W),
                          "unrestricted optimum and map",unrestricted(h),flush=True)
                    return
                counts['planar']+=1
                if example is None or k>example[0]:
                    example=(k,detail(h,b,W))
        print("disk order",n,"sphere representatives",len(spheres),dict(counts),flush=True)
        if n==10 and example:
            print("Example:",example,flush=True)
        if n<10:
            spheres=expand(spheres)
first_run()
```
