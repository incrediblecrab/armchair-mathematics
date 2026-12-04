```python
import itertools as I
import random, time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool, WCNF
from pysat.card import CardEnc, EncType
from pysat.examples.rc2 import RC2

def e(a,b):
    return tuple(sorted((a,b)))

def core_params(w,E):
    L=len(w)
    sym=[]
    for i,d in I.product(range(L),(-1,1)):
        p=tuple((i+d*j)%L for j in range(L))
        f=dict(zip(w,(w[t] for t in p)))
        if (all(f[x]==w[t] for x,t in zip(w,p)) and len(set(f.values()))==len(set(w))
                and {e(f[x],f[y]) for x,y in E}==set(E)):
            sym.append(p)
    for c in I.product(range(7),repeat=L):
        if sum(c)>=4 and all(c<=tuple(c[i] for i in p) for p in sym):
            yield c

def build(w,E,c):
    B=sum(c)
    n=B+len(set(w))
    g=nx.cycle_graph(B)
    g.add_nodes_from(range(B,n))
    g.add_edges_from((B+x,B+y) for x,y in E)
    marks=[]
    i=0
    for v,k in zip(w,c):
        h=B+v
        g.add_edges_from((h,j%B) for j in range(i,i+k+1))
        if k>=5:
            marks.append((h,(i+2)%B,(i+3)%B))
        i+=k
    if g.number_of_edges()!=3*n-3-B or sum(nx.triangles(g).values())!=3*(2*n-2-B):
        return
    cone=g.copy()
    cone.add_edges_from((n,i) for i in range(B))
    if not nx.check_planarity(cone)[0]:
        return
    assert sum(nx.triangles(cone).values())==3*(2*len(cone)-4)
    return g,list(range(B)),marks

def flip(g,B):
    outer={e(i,(i+1)%B) for i in range(B)}
    ids={a:i+1 for i,a in enumerate(sorted({e(x,y) for x,y in g.edges}-outer))}
    clauses=[]
    for v in g:
        row=[(x,ids[e(v,x)]) for x in g[v] if e(v,x) in ids]
        clauses.append([a for x,a in row])
        for (x,a),(y,c) in I.combinations(row,2):
            if g.has_edge(x,y):
                clauses.append([-a,-c])
    with Solver(name='g4',bootstrap_with=clauses) as s:
        if not s.solve():
            return
        model=set(s.get_model())
        chosen=[a for a,t in ids.items() if t in model]
        W=[]
        for v in range(len(g)):
            x=next((x for x in g[v] if e(x,v) in chosen))
            W.append(tuple(sorted({x}|(set(g[v])&set(g[x])))))
        return W

def union(g,W):
    H=nx.empty_graph(len(g))
    for v,t in enumerate(W):
        assert len(t)==len(set(t))==min(3,g.degree(v)) and set(t)<=set(g[v])
        H.add_edges_from(I.combinations(t,2))
    return H

def direct_D(g):
    pool=IDPool()
    f=WCNF()
    X=lambda v,i:pool.id(('col',v,i))
    for v in g:
        row=[X(v,i) for i in range(4)]
        f.append(row)
        for a,b in I.combinations(row,2):
            f.append([-a,-b])
    for v in g:
        for j in range(1,min(3,g.degree(v))+1):
            t=pool.id(('score',v,j))
            for small in I.combinations(range(4),j-1):
                f.append([-t]+[X(u,i) for u in g[v] for i in range(4) if i not in small])
            f.append([t],weight=1)
    with RC2(f) as s:
        m=set(s.compute())
        C=[next(i for i in range(4) if X(v,i) in m) for v in range(len(g))]
        D=sum(max(0,min(3,g.degree(v))-len({C[x] for x in g[v]})) for v in g)
        assert s.cost==D
        return D,C

def witness(g,marks,seed,deadline):
    pool=IDPool()
    forbid={v:set() for v in g}
    for h,a,b in marks:
        forbid[h].update((a,b))
    rows=[]
    clauses=[]
    eid={}
    for v in range(len(g)):
        row=[]
        for t in I.combinations(sorted(set(g[v])-forbid[v]),min(3,g.degree(v))):
            a=pool.id(('w',v,t))
            pairs=tuple(I.combinations(t,2))
            row.append((a,t,pairs,sum(g.has_edge(*f) for f in pairs)))
            for f in pairs:
                if f not in eid:
                    eid[f]=pool.id(('edge',f))
                clauses.append([-a,eid[f]])
        ids=[t[0] for t in row]
        clauses.append(ids)
        if len(ids)>1:
            clauses.extend(CardEnc.atmost(ids,1,vpool=pool,encoding=EncType.seqcounter).clauses)
        rows.append(row)
    rng=random.Random(seed)
    def prefix():
        used=set()
        H=nx.empty_graph(len(g))
        out=[]
        for v in sorted(g,key=lambda v:(len(rows[v]),rng.random())):
            options=sorted(rows[v],key=lambda o:(sum(f not in used for f in o[2]),-o[3],rng.random()))
            for a,t,pairs,q in options:
                new=[f for f in pairs if f not in used]
                H.add_edges_from(new)
                if not new or nx.check_planarity(H)[0]:
                    out.append(a)
                    used.update(new)
                    break
                H.remove_edges_from(new)
            else:
                break
        return out
    with Solver(name='g4',bootstrap_with=clauses) as s:
        k=0
        while time.monotonic()<deadline:
            pref=prefix() if k<6 or k%4==0 else []
            if not s.solve(assumptions=pref):
                if not pref or not s.solve():
                    return 'UNSAT',None,k
            model=set(s.get_model())
            W=[next(t for a,t,es,q in row if a in model) for row in rows]
            H=union(g,W)
            if nx.check_planarity(H)[0]:
                return 'planar',W,k
            K=nx.algorithms.planarity.get_counterexample(H)
            s.add_clause([-eid[e(x,y)] for x,y in K.edges])
            k+=1
    return 'unknown',None,k

def color(g,W):
    H=union(g,W)
    ok,emb=nx.check_planarity(H)
    assert ok
    emb.check_structure()
    X=lambda v,c:1+4*v+c
    clauses=[]
    for v in g:
        row=[X(v,c) for c in range(4)]
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in I.combinations(row,2))
    for a,b in H.edges:
        clauses.extend([-X(a,c),-X(b,c)] for c in range(4))
    with Solver(name='g4',bootstrap_with=clauses) as s:
        assert s.solve()
        m=set(s.get_model())
        C=[next(c for c in range(4) if X(v,c) in m) for v in range(len(g))]
    assert all(len({C[x] for x in g[v]})>=min(3,g.degree(v)) for v in g)
    return ''.join(map(str,C))

def grow(g,rim,W,h,a,b):
    i=rim.index(a)
    assert rim[(i+1)%len(rim)]==b
    l,r=rim[(i-1)%len(rim)],rim[(i+2)%len(rim)]
    old=union(g,W)
    assert set(W[h]).isdisjoint((a,b))
    assert all(g.degree(v)==3 and h in g[v] for v in (l,a,b,r))
    assert old.degree(a)==old.degree(b)==3
    x,y=len(g),len(g)+1
    g.remove_edge(a,b)
    g.add_edges_from([(a,x),(x,y),(y,b),(h,x),(h,y)])
    rim[i+1:i+1]=[x,y]
    W[a]=(l,x,h)
    W[b]=(y,r,h)
    W.extend([(a,y,h),(x,b,h)])
    old.remove_edges_from([(l,b),(a,r)])
    old.add_edges_from([(l,x),(x,b),(h,x),(a,y),(y,r),(h,y)])
    assert nx.utils.graphs_equal(old,union(g,W))
    return x,y

def run():
    cores=[
        ('point',(0,),()),
        ('edge',(0,1),((0,1),)),
        ('triangle',(0,1,2),((0,1),(0,2),(1,2))),
        ('P3',(0,1,2,1),((0,1),(1,2))),
    ]
    stop=time.monotonic()+253
    total=Counter()
    for name,w,E in cores:
        counts=Counter()
        uncertain=[]
        best=None
        for idx,c in enumerate(core_params(w,E)):
            if time.monotonic()>=stop:
                print('TIME LIMIT',name,c,dict(counts),flush=True)
                return
            raw=build(w,E,c)
            if raw is None:
                continue
            g,rim,marks=raw
            counts['valid_templates']+=1
            W=flip(g,len(rim))
            if W is not None:
                assert not marks
                counts['flip']+=1
                k=0
            else:
                counts['no_flip']+=1
                status,W,k=witness(g,marks,302137+idx,min(stop,time.monotonic()+4))
                counts['cuts']+=k
                if status!='planar':
                    if status=='UNSAT':
                        print('guarded UNSAT',name,c,marks,flush=True)
                        st,W0,k0=witness(g,[],74001+idx,min(stop,time.monotonic()+20))
                        print('unrestricted planar status',st,'cuts',k0,'D* and map',direct_D(g),flush=True)
                    uncertain.append((c,status))
                    continue
            basecolor=color(g,W)
            counts['certified']+=1
            if marks:
                counts['extensible_templates']+=1
                for h,a,b in marks:
                    for _ in range(2):
                        a,b=grow(g,rim,W,h,a,b)
                        counts['two_vertex_lifts_checked']+=1
                growncolor=color(g,W)
                if best is None or len(g)>best[0]:
                    best=(len(g),c,basecolor,growncolor)
        print(name,dict(counts),'unsettled',uncertain,'largest simultaneous lift',best,flush=True)
        total.update(counts)
    print('TOTAL',dict(total),flush=True)
run()
```
