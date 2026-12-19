```python
import itertools as I
import random, time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool, WCNF
from pysat.card import CardEnc, EncType
from pysat.examples.rc2 import RC2

def edge(x,y):
    return min(x,y),max(x,y)

def compositions(b,k):
    for cuts in I.combinations(range(1,b+k),k-1):
        a=(0,)+cuts+(b+k,)
        yield tuple(y-x-1 for x,y in zip(a,a[1:]))

def parameters(b,w,E):
    L=len(w)
    perms=set()
    for i,d in I.product(range(L),(-1,1)):
        p=tuple((i+d*j)%L for j in range(L))
        f=dict(zip(w,(w[t] for t in p)))
        if (all(f[x]==w[t] for x,t in zip(w,p)) and len(set(f.values()))==len(set(w))
                and {edge(f[x],f[y]) for x,y in E}==set(E)):
            perms.add(p)
    return [c for c in compositions(b,L) if all(c<=tuple(c[i] for i in p) for p in perms)]

def build(n,w,E,c):
    b=n-len(set(w))
    g=nx.cycle_graph(b)
    g.add_nodes_from(range(b,n))
    g.add_edges_from((b+x,b+y) for x,y in E)
    i=0
    for v,k in zip(w,c):
        g.add_edges_from((b+v,j%b) for j in range(i,i+k+1))
        i+=k
    assert i==b
    if g.number_of_edges()!=3*n-3-b or sum(nx.triangles(g).values())!=3*(2*n-2-b):
        return
    cone=g.copy()
    cone.add_edges_from((n,i) for i in range(b))
    if not nx.check_planarity(cone)[0]:
        return
    assert cone.number_of_edges()==3*(n+1)-6
    assert sum(nx.triangles(cone).values())==3*(2*(n+1)-4)
    return g

def flip_cover(g,b):
    outer={edge(i,(i+1)%b) for i in range(b)}
    ids={e:i+1 for i,e in enumerate(sorted({edge(x,y) for x,y in g.edges}-outer))}
    clauses=[]
    for v in g:
        row=[(u,ids[edge(u,v)]) for u in g[v] if edge(u,v) in ids]
        clauses.append([a for u,a in row])
        for (u,a),(w,c) in I.combinations(row,2):
            if g.has_edge(u,w):
                clauses.append([-a,-c])
    with Solver(name='g4',bootstrap_with=clauses) as s:
        return s.solve()

def optimum(g):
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
        D=sum(max(0,min(3,g.degree(v))-len({C[u] for u in g[v]})) for v in g)
        assert s.cost==D
        return D,C

def certificate(g,seed,deadline):
    pool=IDPool()
    eid={}
    clauses=[]
    rows=[]
    for v in range(len(g)):
        row=[]
        for t in I.combinations(sorted(g[v]),min(3,g.degree(v))):
            a=pool.id(('triple',v,t))
            es=tuple(I.combinations(t,2))
            row.append((a,t,es,sum(g.has_edge(*e) for e in es)))
            for e in es:
                if e not in eid:
                    eid[e]=pool.id(('edge',e))
                clauses.append([-a,eid[e]])
        ids=[o[0] for o in row]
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
            options=sorted(rows[v],key=lambda o:(sum(e not in used for e in o[2]),-o[3],rng.random()))
            for a,t,es,q in options:
                new=[e for e in es if e not in used]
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
        cuts=0
        while time.monotonic()<deadline:
            pref=prefix() if cuts<8 or cuts%4==0 else []
            if not s.solve(assumptions=pref):
                if not pref or not s.solve():
                    return 'UNSAT',None,cuts
            m=set(s.get_model())
            W=[next(t for a,t,es,q in row if a in m) for row in rows]
            H=nx.empty_graph(len(g))
            for v,t in enumerate(W):
                assert set(t)<=set(g[v]) and len(t)==min(3,g.degree(v))
                H.add_edges_from(I.combinations(t,2))
            planar,emb=nx.check_planarity(H)
            if planar:
                emb.check_structure()
                return 'planar',W,cuts
            K=nx.algorithms.planarity.get_counterexample(H)
            s.add_clause([-eid[edge(x,y)] for x,y in K.edges])
            cuts+=1
        return 'unresolved',None,cuts

def color_certificate(g,W):
    X=lambda v,c:1+4*v+c
    clauses=[]
    H=nx.empty_graph(len(g))
    for t in W:
        H.add_edges_from(I.combinations(t,2))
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
    seen=[len({C[u] for u in g[v]}) for v in range(len(g))]
    assert all(seen[v]>=min(3,g.degree(v)) for v in g)
    return ''.join(map(str,C)),seen,H.number_of_edges()

def run():
    n=19
    cores=[
        ('point',(0,),()),
        ('edge',(0,1),((0,1),)),
        ('triangle',(0,1,2),((0,1),(0,2),(1,2))),
        ('P3',(0,1,2,1),((0,1),(1,2))),
        ('P4',(0,1,2,3,2,1),((0,1),(1,2),(2,3))),
        ('claw',(0,1,0,2,0,3),((0,1),(0,2),(0,3))),
        ('paw',(0,1,2,0,3),((0,1),(0,2),(1,2),(0,3))),
        ('diamond',(0,1,2,3),((0,1),(1,2),(2,3),(0,3),(0,2))),
    ]
    stop=time.monotonic()+250
    for h,(name,w,E) in enumerate(cores):
        b=n-len(set(w))
        pars=parameters(b,w,E)
        random.Random(1903+h).shuffle(pars)
        stat=Counter()
        hardest=None
        unknown=[]
        for idx,c in enumerate(pars):
            if time.monotonic()>=stop or (h>=4 and stat['no_cover']>=48):
                break
            stat['parameters_checked']+=1
            g=build(n,w,E,c)
            if g is None:
                continue
            stat['valid']+=1
            if flip_cover(g,b):
                stat['flip']+=1
                continue
            stat['no_cover']+=1
            status,W,k=certificate(g,1009+idx,min(stop,time.monotonic()+4))
            stat[status]+=1
            stat['Kuratowski_cuts']+=k
            if status=='UNSAT':
                print('PLANAR WITNESS IMPOSSIBLE',n,b,name,w,E,c,'edges',sorted(edge(x,y) for x,y in g.edges),
                      'cuts',k,'unrestricted optimum and map',optimum(g),flush=True)
                return
            if status=='unresolved':
                unknown.append(c)
            else:
                C,S,m=color_certificate(g,W)
                if hardest is None or k>hardest[0]:
                    hardest=(k,c,W,C,S,m)
        print(name,'parameter_space',len(pars),dict(stat),'unresolved_parameters',unknown,flush=True)
        if hardest:
            print('example (cuts, counts, triples, colors, neighborhood color counts, union size)',hardest,flush=True)
        if time.monotonic()>=stop:
            return

run()
```
