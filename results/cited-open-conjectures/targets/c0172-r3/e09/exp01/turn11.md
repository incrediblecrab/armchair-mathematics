```python
import itertools as I
import random, time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool, WCNF
from pysat.examples.rc2 import RC2

cores=[
    ((0,1,2,3),((0,1),(0,3),(0,4),(1,2),(1,4),(2,3),(2,4),(3,4))),
    ((0,1,2,3,4),((0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4))),
    ((0,1,0,2,3,4),((0,1),(0,2),(0,3),(0,4),(2,3),(3,4))),
    ((0,1,0,2,3,4),((0,1),(0,2),(0,4),(2,3),(2,4),(3,4))),
    ((0,1,2,0,3,4),((0,1),(0,2),(0,3),(0,4),(1,2),(3,4))),
    ((0,1,0,2,0,3,4),((0,1),(0,2),(0,3),(0,4),(3,4))),
    ((0,1,0,2,3,2,4),((0,1),(0,2),(0,4),(2,3),(2,4))),
    ((0,1,0,2,3,4,2),((0,1),(0,2),(2,3),(2,4),(3,4))),
    ((0,1,0,2,0,3,0,4),((0,1),(0,2),(0,3),(0,4))),
    ((0,1,0,2,0,3,4,3),((0,1),(0,2),(0,3),(3,4))),
]
def edge(x,y):
    return (x,y) if x<y else (y,x)

def symmetries(w,E):
    out=set()
    for i,d in I.product(range(len(w)),(1,-1)):
        p=tuple((i+d*j)%len(w) for j in range(len(w)))
        f=dict(zip(w,(w[j] for j in p)))
        if any(f[x]!=w[j] for x,j in zip(w,p)) or len(set(f.values()))!=len(f):
            continue
        hidden=sorted(set(range(5))-set(w))
        for t in I.permutations(hidden):
            m=f|dict(zip(hidden,t))
            if {edge(m[x],m[y]) for x,y in E}==set(E):
                out.add(p)
    return out

def raw(w,E,c):
    B=sum(c)
    g=[set() for _ in range(B+5)]
    def add(x,y):
        g[x].add(y)
        g[y].add(x)
    for i in range(B):
        add(i,(i+1)%B)
    for x,y in E:
        add(B+x,B+y)
    paths=[]
    i=0
    for v,z in zip(w,c):
        P=tuple(j%B for j in range(i,i+z+1))
        paths.append((B+v,P))
        for j in P:
            add(B+v,j)
        i+=z
    return g,paths

def valid(g,B):
    n=len(g)
    E=[(a,b) for a,row in enumerate(g) for b in row if a<b]
    return len(E)==3*n-3-B and sum(len(g[a]&g[b]) for a,b in E)==3*(2*n-2-B)

def Hgraph(n,edges):
    H=nx.empty_graph(n)
    H.add_edges_from(edges)
    return H

def union(W):
    return {edge(x,y) for t in W for x,y in I.combinations(t,2)}

def legal(g,W):
    return len(g)==len(W) and all(len(t)==len(set(t))==min(3,len(g[v])) and set(t)<=g[v]
                                 for v,t in enumerate(W))

def search(g,seed,deadline):
    n=len(g)
    pool=IDPool(start_from=n*n+1)
    eid=lambda e:1+e[0]*n+e[1]
    rows=[]
    clauses=[]
    for v in range(n):
        row=[]
        for t in I.combinations(sorted(g[v]),min(3,len(g[v]))):
            a=pool.id()
            es=tuple(I.combinations(t,2))
            row.append((a,t,es,sum(y in g[x] for x,y in es)))
            clauses.extend([-a,eid(e)] for e in es)
        ids=[a for a,t,es,q in row]
        clauses.append(ids)
        if len(ids)>1:
            clauses.extend(CardEnc.atmost(ids,1,vpool=pool,encoding=EncType.seqcounter).clauses)
        rows.append(row)
    rng=random.Random(seed)
    forced=[row[0] for row in rows if len(row)==1]
    def prefix():
        used={e for _,_,es,_ in forced for e in es}
        pref=[a for a,_,_,_ in forced]
        H=Hgraph(n,used)
        for v in sorted((v for v in range(n) if len(rows[v])>1),key=lambda v:(len(rows[v]),rng.random())):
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
    with Solver(name='g4',bootstrap_with=clauses) as s:
        while time.monotonic()<deadline:
            pref=prefix() if cuts<8 or cuts%4==0 else []
            if not s.solve(assumptions=pref):
                if not pref or not s.solve():
                    return 'UNSAT',None,cuts
            m=set(s.get_model())
            W=[next(t for a,t,es,_ in row if a in m) for row in rows]
            H=Hgraph(n,union(W))
            if nx.check_planarity(H)[0]:
                assert legal(g,W)
                return 'planar',W,cuts
            K=nx.algorithms.planarity.get_counterexample(H)
            s.add_clause([-eid(edge(x,y)) for x,y in K.edges])
            cuts+=1
    return 'unfinished',None,cuts

def exact_D(g):
    pool=IDPool()
    f=WCNF()
    X=lambda v,i:pool.id(('col',v,i))
    for v,row in enumerate(g):
        f.append([X(v,i) for i in range(4)])
        for a,b in I.combinations(range(4),2):
            f.append([-X(v,a),-X(v,b)])
        for j in range(1,min(3,len(row))+1):
            t=pool.id(('score',v,j))
            for small in I.combinations(range(4),j-1):
                f.append([-t]+[X(u,i) for u in row for i in range(4) if i not in small])
            f.append([t],weight=1)
    with RC2(f) as s:
        m=set(s.compute())
        C=[next(i for i in range(4) if X(v,i) in m) for v in range(len(g))]
        assert s.cost==sum(max(0,min(3,len(row))-len({C[x] for x in row})) for row in g)
        return s.cost,''.join(map(str,C))

def grow(g,W,h,l,a,b,r):
    assert g[a]=={l,b,h} and g[b]=={a,r,h} and len({l,a,b,r,h})==5
    oldh=W[h]
    W[h]=()
    H=Hgraph(len(g),union(W))
    ok,emb=nx.check_planarity(H)
    assert ok
    for v,u in [(a,r),(b,l)]:
        row=list(emb.neighbors_cw_order(v))
        assert h in row and u in row
        assert (row.index(h)-row.index(u))%len(row) in {1,len(row)-1},(v,row,u,h)
    x,y=len(g),len(g)+1
    g[a].remove(b)
    g[b].remove(a)
    g.extend([{a,y,h},{x,b,h}])
    g[h].update((x,y))
    g[a].add(x)
    g[b].add(y)
    W[a]=(l,x,h)
    W[b]=(y,r,h)
    W.extend([(a,y,h),(x,b,h)])
    W[h]=(l,b,x)
    H.add_edges_from([(x,l),(x,b),(x,h),(y,a),(y,r),(y,h)])
    assert legal(g,W) and union(W)<={edge(v,u) for v,u in H.edges}
    assert nx.check_planarity(H)[0]
    return a,x,y,b,bool(set(oldh)&{a,b})

def projected(w,E,c,W):
    g,paths=raw(w,E,c)
    n=len(g)
    old=union(W)
    ix=[i for i,z in enumerate(c) if z]
    for bits in I.product((0,1),repeat=len(ix)):
        fold={}
        d=list(c)
        for k,i in zip(bits,ix):
            if k:
                l,a,b,r=paths[i][1][:4]
                fold[a]=r
                fold[b]=l
                d[i]-=2
        B=sum(d)
        if B<4:
            continue
        g,_=raw(w,E,d)
        if not valid(g,B):
            continue
        assert all(y not in fold and edge(x,y) in old for x,y in fold.items())
        keep=[x for x in range(n) if x not in fold]
        lab={v:i for i,v in enumerate(keep)}
        p=[lab[fold.get(x,x)] for x in range(n)]
        U=[tuple(p[y] for y in W[v]) for v in keep]
        if legal(g,U):
            yield tuple(d),True
            continue
        minor={edge(p[x],p[y]) for x,y in old if p[x]!=p[y]}
        for v,t in enumerate(U):
            if len(set(t))==len(t)==min(3,len(g[v])) and set(t)<=g[v]:
                continue
            U[v]=next((s for s in I.combinations(sorted(g[v]),min(3,len(g[v])))
                       if all(e in minor for e in I.combinations(s,2))),())
        good=legal(g,U)
        if good:
            assert union(U)<=minor
        yield tuple(d),good

def run():
    start=time.monotonic()
    stop=start+250
    total=Counter()
    for h,(w,E) in enumerate(cores):
        group=symmetries(w,E)
        canon=lambda c:min(tuple(c[i] for i in p) for p in group)
        stats=Counter()
        solved=set()
        todo=set()
        for ix,c in enumerate(I.product((0,3,4),repeat=len(w))):
            if sum(c)<4 or c!=canon(c):
                continue
            if time.monotonic()>stop:
                print('PARTIAL seed stage',h,c,dict(stats),'previous totals',dict(total),flush=True)
                return
            g,paths=raw(w,E,c)
            if not valid(g,sum(c)):
                continue
            cone=Hgraph(len(g)+1,[(v,u) for v,row in enumerate(g) for u in row if v<u])
            cone.add_edges_from((len(g),v) for v in range(sum(c)))
            assert nx.check_planarity(cone)[0]
            status,W,k=search(g,9919*h+ix,min(stop,time.monotonic()+3))
            if status!='planar':
                print('unrestricted seed',h,c,status,k,'D*',exact_D(g),flush=True)
                return
            stats['seeds']+=1
            stats['K_cuts']+=k
            for d,good in projected(w,E,c,W):
                (solved if good else todo).add(canon(d))
            if stats['seeds']%7==1:
                for hub,P in paths:
                    if len(P)>=4:
                        l,a,b,r=P[:4]
                        for step in range(2):
                            l,a,b,r,touched=grow(g,W,hub,l,a,b,r)
                            stats['unguarded_lifts_checked']+=1
                            stats['lifts_replacing_hub_triple_using_a_or_b']+=touched
        todo-=solved
        stats['direct_fallbacks']=len(todo)
        for i,c in enumerate(sorted(todo)):
            if time.monotonic()>stop:
                print('PARTIAL fallback',h,c,dict(stats),'previous totals',dict(total),flush=True)
                return
            g,_=raw(w,E,c)
            status,W,k=search(g,100007+h*73+i,min(stop,time.monotonic()+3))
            if status!='planar':
                print('unrestricted fallback',h,c,status,k,'D*',exact_D(g),flush=True)
                return
            solved.add(c)
            stats['K_cuts']+=k
        stats['bounded_valid']=len(solved)
        print('five-vertex core',h,dict(stats),'elapsed',round(time.monotonic()-start,1),flush=True)
        total.update(stats)
    print('TOTAL',dict(total),flush=True)

run()
```
