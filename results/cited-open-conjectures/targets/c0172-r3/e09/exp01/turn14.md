```python
import itertools as I
import time, random
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import WCNF, IDPool
from pysat.examples.rc2 import RC2

def edge(x,y):
    return min(x,y),max(x,y)

def example():
    B=22
    G=nx.cycle_graph(B)
    G.add_edges_from((B+x,B+y) for x,y in [(0,1),(0,2),(0,3),(0,4),(1,2),(3,4)])
    pos=0
    for v,z in zip((0,1,2,0,3,4),(4,3,4,4,4,3)):
        G.add_edges_from((B+v,i%B) for i in range(pos,pos+z+1))
        pos+=z
    cone=G.copy()
    cone.add_edges_from((27,i) for i in range(B))
    return G,cone

def exact_D(g):
    pool=IDPool()
    f=WCNF()
    X=lambda v,c:pool.id(('col',v,c))
    for v in g:
        f.append([X(v,c) for c in range(4)])
        for c,d in I.combinations(range(4),2):
            f.append([-X(v,c),-X(v,d)])
        for j in range(1,min(3,g.degree(v))+1):
            t=pool.id(('sees',v,j))
            for small in I.combinations(range(4),j-1):
                f.append([-t]+[X(u,c) for u in g[v] for c in range(4) if c not in small])
            f.append([t],weight=1)
    with RC2(f) as s:
        m=set(s.compute())
        C=[next(c for c in range(4) if X(v,c) in m) for v in range(len(g))]
        S=[len({C[x] for x in g[v]}) for v in range(len(g))]
        assert s.cost==sum(max(0,min(3,g.degree(v))-S[v]) for v in g)
        return s.cost,''.join(map(str,C)),S

def verify_K(K):
    K=K.copy()
    K.remove_nodes_from(list(nx.isolates(K)))
    while True:
        v=next((v for v in K if K.degree(v)==2),None)
        if v is None:
            break
        a,b=K[v]
        assert a!=b and not K.has_edge(a,b)
        K.remove_node(v)
        K.add_edge(a,b)
    if nx.is_isomorphic(K,nx.complete_graph(5)):
        return 'K5'
    assert nx.is_isomorphic(K,nx.complete_bipartite_graph(3,3))
    return 'K33'

def boundary_proof(g,b):
    # A CEGAR certificate for boundary constraints only, independently checked on the
    # Cartesian product of the choices, without trusting the final SAT result.
    rows=[]
    clauses=[]
    n=len(g)
    eid=lambda e:1+e[0]*n+e[1]
    pool=IDPool(start_from=1+n*n)
    for v in b:
        row=[]
        for t in I.combinations(sorted(g[v]),min(3,g.degree(v))):
            a=pool.id()
            es=frozenset(I.combinations(t,2))
            row.append((a,es))
            clauses.extend([-a,eid(e)] for e in es)
        clauses.append([a for a,es in row])
        clauses.extend([-a,-c] for (a,_),(c,_) in I.combinations(row,2))
        rows.append(row)
    Ks=[]
    kinds=Counter()
    with Solver(name='g4',bootstrap_with=clauses) as s:
        while s.solve():
            m=set(s.get_model())
            E=set().union(*(es for row in rows for a,es in row if a in m))
            H=nx.Graph()
            H.add_edges_from(E)
            ok,K=nx.check_planarity(H,counterexample=True)
            if ok:
                return False
            kinds[verify_K(K)]+=1
            es=frozenset(edge(x,y) for x,y in K.edges)
            Ks.append(es)
            s.add_clause([-eid(e) for e in es])
    forced=set().union(*(row[0][1] for row in rows if len(row)==1))
    optional=[row for row in rows if len(row)>1]
    reduced=[k-forced for k in Ks]
    covered=0
    for choice in I.product(*optional):
        E=set().union(*(es for a,es in choice))
        assert any(z<=E for z in reduced)
        covered+=1
    print('boundary obstruction: forced triples',len(rows)-len(optional),
          'forced edges',len(forced),'other row sizes',[len(row) for row in optional],
          'assignments excluded',covered,'subdivisions',dict(kinds),
          'non-forced edges per subdivision',dict(sorted(Counter(map(len,reduced)).items())),
          flush=True)
    return True

def sphere_ok(G):
    n=len(G)
    return (G.number_of_edges()==3*n-6 and min(dict(G.degree()).values())>=4
            and sum(nx.triangles(G).values())==3*(2*n-4) and nx.check_planarity(G)[0])

def disk(G,p):
    ok,emb=nx.check_planarity(G)
    assert ok
    boundary=list(emb.neighbors_cw_order(p))
    def code(first,d):
        lab={p:0}
        queue=[(p,first)]
        seq=[]
        for v,parent in queue:
            row=list(emb.neighbors_cw_order(v))
            i=row.index(parent)
            seq.append(len(row))
            for j in range(len(row)):
                u=row[(i+j*d)%len(row)]
                if u not in lab:
                    lab[u]=len(lab)
                    queue.append((u,v))
                seq.append(lab[u])
        return bytes(seq)
    sig=min(code(x,d) for x in boundary for d in (1,-1))
    lab={v:i for i,v in enumerate(sorted(set(G)-{p}))}
    h=nx.relabel_nodes(G.subgraph(lab),lab,copy=True)
    b=[lab[x] for x in boundary]
    assert h.subgraph(b).number_of_edges()==len(b)
    return h,b,sig

def has_cover(g,b):
    outer={edge(x,y) for x,y in zip(b,b[1:]+b[:1])}
    ids={e:i+1 for i,e in enumerate(sorted({edge(x,y) for x,y in g.edges}-outer))}
    clauses=[]
    for v in g:
        row=[(x,ids[edge(x,v)]) for x in g[v] if edge(x,v) in ids]
        clauses.append([a for x,a in row])
        for (x,a),(y,c) in I.combinations(row,2):
            if g.has_edge(x,y):
                clauses.append([-a,-c])
    with Solver(name='g4',bootstrap_with=clauses) as s:
        return s.solve()

def solve(g,b,seed,deadline):
    # One-or-more choices suffice: extra choices only enlarge the union. Read one
    # per row to construct a certificate; every negative cut still holds.
    n=len(g)
    pool=IDPool(start_from=n*n+1)
    eid=lambda e:1+e[0]*n+e[1]
    rows=[]
    cnf=[]
    for v in range(n):
        row=[]
        for t in I.combinations(sorted(g[v]),min(3,g.degree(v))):
            a=pool.id()
            es=tuple(I.combinations(t,2))
            row.append((a,t,es,sum(g.has_edge(*e) for e in es)))
            cnf.extend([-a,eid(e)] for e in es)
        cnf.append([o[0] for o in row])
        rows.append(row)
    forced=[row[0] for row in rows if len(row)==1]
    startE={e for a,t,es,q in forced for e in es}
    rng=random.Random(seed)
    movable=[v for v in range(n) if len(rows[v])>1]
    def prefix():
        used=set(startE)
        pref=[a for a,t,es,q in forced]
        H=nx.empty_graph(n)
        H.add_edges_from(used)
        for v in sorted(movable,key=lambda v:(len(rows[v]),rng.random())):
            for a,t,es,_ in sorted(rows[v],key=lambda o:(sum(e not in used for e in o[2]),-o[3],rng.random())):
                more=[e for e in es if e not in used]
                H.add_edges_from(more)
                if not more or nx.check_planarity(H)[0]:
                    used.update(more)
                    pref.append(a)
                    break
                H.remove_edges_from(more)
            else:
                break
        return pref
    cuts=0
    with Solver(name='g4',bootstrap_with=cnf) as s:
        while time.monotonic()<deadline:
            pref=prefix() if cuts<8 or cuts%4==0 else []
            if not s.solve(assumptions=pref):
                if not pref or not s.solve():
                    return 'UNSAT',cuts
            model=set(s.get_model())
            choices=[next((t,es) for a,t,es,_ in row if a in model) for row in rows]
            H=nx.empty_graph(n)
            for v,(t,es) in enumerate(choices):
                assert set(t)<=set(g[v]) and len(t)==min(3,g.degree(v))
                H.add_edges_from(es)
            if nx.check_planarity(H)[0]:
                return 'planar',cuts
            # Prefer a boundary obstruction when it exists.
            H2=nx.empty_graph(n)
            for v in b:
                H2.add_edges_from(choices[v][1])
            if nx.check_planarity(H2)[0]:
                H2=H
            K=nx.algorithms.planarity.get_counterexample(H2)
            s.add_clause([-eid(edge(x,y)) for x,y in K.edges])
            cuts+=1
    return 'unfinished',cuts

def run():
    start=time.monotonic()
    stop=start+250
    g,G=example()
    assert sphere_ok(G) and not has_cover(g,list(range(22)))
    assert boundary_proof(g,list(range(22)))
    print('order-27 independent unrestricted optimum:',exact_D(g),flush=True)
    seen=set()
    candidates=[]
    valid=0
    for a,b in sorted(edge(x,y) for x,y in G.edges):
        F=nx.contracted_nodes(G,a,b,self_loops=False)
        if not sphere_ok(F):
            continue
        valid+=1
        for p in F:
            h,bd,sig=disk(F,p)
            if sig not in seen:
                seen.add(sig)
                candidates.append((a,b,p,h,bd))
    stats=Counter()
    unknown=[]
    best=None
    for i,(a,b,p,h,bd) in enumerate(sorted(candidates,key=lambda x:-len(x[-1]))):
        if time.monotonic()>=stop:
            print('remaining',len(candidates)-i,flush=True)
            break
        if has_cover(h,bd):
            stats['flip']+=1
            continue
        status,k=solve(h,bd,149027+i,min(stop,time.monotonic()+3))
        stats[status]+=1
        stats['K_cuts']+=k
        if status=='unfinished':
            unknown.append((a,b,p,len(bd),k))
        elif status=='UNSAT':
            best=(a,b,p,bd,sorted(edge(x,y) for x,y in h.edges),exact_D(h))
            print('SMALLER witness obstruction:',best,'boundary-only?',boundary_proof(h,bd),flush=True)
            break
    print('one-edge contractions of coned example: admissible edges',valid,
          'distinct marked disks',len(seen),'tested',dict(stats),
          'unfinished tuples (contract a,b; delete p; boundary size; cuts)',unknown,
          'elapsed',round(time.monotonic()-start,1),flush=True)

run()
```
