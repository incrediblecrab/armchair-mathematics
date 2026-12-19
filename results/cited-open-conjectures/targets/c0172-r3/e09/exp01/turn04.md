```python
import itertools as I
import random, time
from collections import Counter, defaultdict, deque
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool, WCNF
from pysat.card import CardEnc, EncType
from pysat.examples.rc2 import RC2

def edge(x,y):
    return (x,y) if x<y else (y,x)

def sphere(r):
    g=nx.octahedral_graph()
    while len(g)<20:
        v=r.randrange(len(g))
        ring=list(nx.cycle_basis(g.subgraph(g[v]))[0])
        assert len(ring)==g.degree(v)
        k=r.randrange(len(ring))
        ring=ring[k:]+ring[:k]
        j=r.randrange(2,len(ring)-1)
        w=len(g)
        for u in ring[1:j]:
            g.remove_edge(v,u)
            g.add_edge(w,u)
        g.add_edges_from([(w,v),(w,ring[0]),(w,ring[j])])
    for _ in range(r.randrange(30)):
        legal=[]
        for a,b in g.edges:
            if min(g.degree(a),g.degree(b))<5:
                continue
            c,d=set(g[a])&set(g[b])
            if not g.has_edge(c,d) and set(g[c])&set(g[d])=={a,b}:
                legal.append((a,b,c,d))
        if not legal:
            break
        a,b,c,d=r.choice(legal)
        g.remove_edge(a,b)
        g.add_edge(c,d)
    assert g.number_of_edges()==54 and sum(nx.triangles(g).values())==108
    ok,emb=nx.check_planarity(g)
    assert ok
    return g,{v:list(emb.neighbors_cw_order(v)) for v in g}

def canon(rot,p):
    def code(first,step):
        lab={p:0}
        queue=[(p,first)]
        out=[]
        for v,parent in queue:
            row=rot[v]
            i=row.index(parent)
            out.append(len(row))
            for j in range(len(row)):
                u=row[(i+j*step)%len(row)]
                if u not in lab:
                    lab[u]=len(lab)
                    queue.append((u,v))
                out.append(lab[u])
        return bytes(out)
    return min(code(x,step) for x in rot[p] for step in (1,-1))

def disk(g,rot,p):
    lab={v:i for i,v in enumerate(sorted(set(g)-{p}))}
    h=nx.relabel_nodes(g.subgraph(lab),lab,copy=True)
    b=[lab[v] for v in rot[p]]
    assert h.subgraph(b).number_of_edges()==len(b)
    assert sum(nx.triangles(h).values())==3*(h.number_of_edges()-len(h)+1)
    return h,b

def cover(g,b):
    outer={edge(x,y) for x,y in zip(b,b[1:]+b[:1])}
    ids={e:i+1 for i,e in enumerate(sorted({edge(x,y) for x,y in g.edges}-outer))}
    clauses=[]
    for v in g:
        row=[(x,ids[edge(v,x)]) for x in g[v] if edge(v,x) in ids]
        clauses.append([a for x,a in row])
        for (x,a),(y,c) in I.combinations(row,2):
            if g.has_edge(x,y):
                clauses.append([-a,-c])
    with Solver(name='g4',bootstrap_with=clauses) as s:
        return s.solve()

def deficit(g,C):
    return sum(max(0,min(3,g.degree(v))-len({C[x] for x in g[v]})) for v in g)

def exact_D(g):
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
        assert s.cost==deficit(g,C)
        return s.cost,C

def proper(H):
    X=lambda v,c:1+4*v+c
    clauses=[]
    for v in H:
        row=[X(v,c) for c in range(4)]
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in I.combinations(row,2))
    for x,y in H.edges:
        clauses.extend([-X(x,c),-X(y,c)] for c in range(4))
    with Solver(name='g4',bootstrap_with=clauses) as s:
        assert s.solve()
        m=set(s.get_model())
        return [next(c for c in range(4) if X(v,c) in m) for v in range(len(H))]

def test(g,seed,deadline):
    pool=IDPool()
    eid={}
    clauses=[]
    rows=[]
    for v in range(len(g)):
        row=[]
        for t in I.combinations(sorted(g[v]),min(3,g.degree(v))):
            a=pool.id(('w',v,t))
            es=tuple(I.combinations(t,2))
            row.append((a,t,es,sum(g.has_edge(*e) for e in es)))
            for e in es:
                if e not in eid:
                    eid[e]=pool.id(('e',e))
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
        pref=[]
        for v in sorted(g,key=lambda v:(len(rows[v]),rng.random())):
            options=sorted(rows[v],key=lambda o:(sum(e not in used for e in o[2]),-o[3],rng.random()))
            for a,t,es,q in options:
                new=[e for e in es if e not in used]
                H.add_edges_from(new)
                if not new or nx.check_planarity(H)[0]:
                    used.update(new)
                    pref.append(a)
                    break
                H.remove_edges_from(new)
            else:
                break
        return pref
    cuts=0
    with Solver(name='g4',bootstrap_with=clauses) as s:
        while time.monotonic()<deadline:
            pref=prefix() if cuts<8 or cuts%3==0 else []
            if not s.solve(assumptions=pref):
                if not pref or not s.solve():
                    return 'UNSAT',cuts,None,None
            m=set(s.get_model())
            W=[next(t for a,t,es,q in row if a in m) for row in rows]
            H=nx.empty_graph(len(g))
            for v,t in enumerate(W):
                assert set(t)<=set(g[v]) and len(t)==min(3,g.degree(v))
                H.add_edges_from(I.combinations(t,2))
            ok,emb=nx.check_planarity(H)
            if ok:
                emb.check_structure()
                C=proper(H)
                assert deficit(g,C)==0
                return 'planar',cuts,W,''.join(map(str,C))
            K=nx.algorithms.planarity.get_counterexample(H)
            s.add_clause([-eid[edge(x,y)] for x,y in K.edges])
            cuts+=1
    return 'unresolved',cuts,None,None

def run():
    rng=random.Random(81246253)
    stop=time.monotonic()+249
    seen=set()
    stats=defaultdict(Counter)
    skipped=Counter()
    unknown=[]
    best=None
    ns=0
    while time.monotonic()<stop and len(seen)<1500 and ns<6000:
        g,rot=sphere(rng)
        ns+=1
        for p in sorted(g,key=lambda v:(stats[g.degree(v)]['planar'],v)):
            k=g.degree(p)
            if k>14 or stats[k]['planar']>=200:
                continue
            d,b=disk(g,rot,p)
            if cover(d,b):
                skipped['flip']+=1
                continue
            sig=canon(rot,p)
            if sig in seen:
                skipped['duplicate_no_cover']+=1
                continue
            if time.monotonic()>=stop:
                break
            seen.add(sig)
            status,cuts,W,C=test(d,ns*20+p,min(stop,time.monotonic()+2.5))
            stats[k][status]+=1
            stats[k]['cuts']+=cuts
            desc=(b,sorted(edge(x,y) for x,y in d.edges))
            if status=='UNSAT':
                print('PLANAR WITNESS UNSAT',desc,'cuts',cuts,'D* and map',exact_D(d),flush=True)
                return
            if status=='unresolved':
                unknown.append((cuts,desc))
            elif best is None or cuts>best[0]:
                best=(cuts,desc,W,C)
            if len(seen)>=1500:
                break
        if ns%100==0:
            print('progress spheres',ns,'distinct no-cover disks',len(seen),flush=True)
    print('sampled spheres',ns,'distinct no-cover disks',len(seen),'skipped',dict(skipped))
    print('exact results by boundary size',{k:dict(stats[k]) for k in sorted(stats) if stats[k]})
    print('hardest solved (cuts, (boundary,edges), witness, colors)',best)
    print('unfinished count',len(unknown),'first two',unknown[:2])
run()
```
