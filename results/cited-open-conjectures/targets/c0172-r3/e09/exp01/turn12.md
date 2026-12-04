```python
import itertools as I
import random, time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool, WCNF
from pysat.card import CardEnc, EncType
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

def sym(w,E):
    out=set()
    for i,d in I.product(range(len(w)),(1,-1)):
        p=tuple((i+d*j)%len(w) for j in range(len(w)))
        f=dict(zip(w,(w[j] for j in p)))
        hidden=sorted(set(range(5))-set(w))
        if any(f[x]!=w[j] for x,j in zip(w,p)) or len(set(f.values()))!=len(f):
            continue
        for t in I.permutations(hidden):
            m=f|dict(zip(hidden,t))
            if {edge(m[x],m[y]) for x,y in E}==set(E):
                out.add(p)
    return out

def raw(w,E,c):
    B=sum(c)
    assert B>=4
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
        for t in P:
            add(B+v,t)
        paths.append((B+v,P))
        i+=z
    return g,paths

def valid(g,embedding=False):
    n=len(g)
    B=n-5
    es=[(a,b) for a,row in enumerate(g) for b in row if a<b]
    if len(es)!=3*n-3-B or sum(len(g[a]&g[b]) for a,b in es)!=3*(2*n-2-B):
        return False
    if embedding:
        G=nx.empty_graph(n+1)
        G.add_edges_from(es)
        G.add_edges_from((n,i) for i in range(B))
        assert nx.check_planarity(G)[0] and sum(nx.triangles(G).values())==3*(2*(n+1)-4)
    return True

def foldmap(g,paths):
    f={}
    owner={}
    for i,(h,P) in enumerate(paths):
        if len(P)>=4:
            l,a,b,r=P[:4]
            assert g[a]=={l,b,h} and g[b]=={a,r,h} and len({l,a,b,r,h})==5
            assert l in g[h] and r in g[h]
            assert a not in f and b not in f
            f[a]=r
            f[b]=l
            owner[a]=owner[b]=i
    assert not(set(f)&set(f.values()))
    return f,owner

def injective(v,t,f,owner):
    possible=set()
    for u in t:
        images={u}
        if u in f and owner.get(v)!=owner[u]:
            images.add(f[u])
        if possible&images:
            return False
        possible.update(images)
    return True

def Hgraph(n,es):
    H=nx.empty_graph(n)
    H.add_edges_from(es)
    return H

def union(W):
    return {edge(x,y) for t in W for x,y in I.combinations(t,2)}

def search(g,paths,guard,seed,deadline):
    n=len(g)
    f,owner=foldmap(g,paths) if guard else ({},{})
    pool=IDPool(start_from=1+n*n)
    eid=lambda e:1+n*e[0]+e[1]
    rows=[]
    clauses=[]
    for v,row in enumerate(g):
        opts=[]
        for t in I.combinations(sorted(row),min(3,len(row))):
            if guard and not injective(v,t,f,owner):
                continue
            a=pool.id()
            es=tuple(I.combinations(t,2))
            opts.append((a,t,es,sum(y in g[x] for x,y in es)))
            clauses.extend([-a,eid(e)] for e in es)
        ids=[a for a,t,es,q in opts]
        clauses.append(ids)
        if len(ids)>1:
            clauses.extend(CardEnc.atmost(ids,1,vpool=pool,encoding=EncType.seqcounter).clauses)
        rows.append(opts)
    rng=random.Random(seed)
    forced=[row[0] for row in rows if len(row)==1]
    def prefix():
        used={e for _,_,es,_ in forced for e in es}
        H=Hgraph(n,used)
        pref=[a for a,_,_,_ in forced]
        order=sorted((v for v in range(n) if len(rows[v])!=1),key=lambda v:(len(rows[v]),rng.random()))
        best=list(pref)
        budget=48+len(order)*2
        def dfs(i):
            nonlocal best,budget
            if len(pref)>len(best):
                best=list(pref)
            if i==len(order):
                return True
            options=sorted(rows[order[i]],key=lambda o:(sum(e not in used for e in o[2]),-o[3],rng.random()))
            for a,t,es,_ in options:
                new=[e for e in es if e not in used]
                if budget<=0:
                    break
                H.add_edges_from(new)
                budget-=1
                if not new or nx.check_planarity(H)[0]:
                    used.update(new)
                    pref.append(a)
                    if dfs(i+1):
                        return True
                    pref.pop()
                    used.difference_update(new)
                H.remove_edges_from(new)
            return False
        dfs(0)
        return best
    cuts=0
    with Solver(name='g4',bootstrap_with=clauses) as s:
        while time.monotonic()<deadline:
            pref=prefix() if cuts<8 or cuts%4==0 else []
            if not s.solve(assumptions=pref):
                if not pref or not s.solve():
                    return 'UNSAT',None,cuts
            m=set(s.get_model())
            W=[next(t for a,t,es,q in row if a in m) for row in rows]
            H=Hgraph(n,union(W))
            ok,emb=nx.check_planarity(H)
            if ok:
                emb.check_structure()
                assert all(len(set(t))==len(t)==min(3,len(g[v])) and set(t)<=g[v] for v,t in enumerate(W))
                assert all(edge(x,y) in H.edges for x,y in f.items())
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

def projected(w,E,c,W,paths,check_all):
    f,owner=foldmap(raw(w,E,c)[0],paths)
    assert all(injective(v,t,f,owner) for v,t in enumerate(W))
    for d in I.product(*[(0,) if z==0 else (z,z-2) for z in c]):
        if sum(d)<4:
            continue
        if check_all:
            removed={x for x in f if c[owner[x]]!=d[owner[x]]}
            keep=[x for x in range(len(W)) if x not in removed]
            lab={v:i for i,v in enumerate(keep)}
            p=[lab[f[v] if v in removed else v] for v in range(len(W))]
            U=[tuple(p[y] for y in W[v]) for v in keep]
            g,_=raw(w,E,d)
            assert all(len(set(t))==len(t)==min(3,len(g[v])) and set(t)<=g[v] for v,t in enumerate(U))
            assert union(U)<={edge(p[x],p[y]) for x,y in union(W) if p[x]!=p[y]}
        yield d

def run():
    start=time.monotonic()
    stop=start+248
    total=Counter()
    for h,(w,E) in enumerate(cores):
        group=sym(w,E)
        canon=lambda c:min(tuple(c[i] for i in p) for p in group)
        stats=Counter()
        solved=set()
        todo=set()
        cases=sorted((c for c in I.product((0,3,4),repeat=len(w)) if sum(c)>=4 and c==canon(c)),
                     key=lambda c:(sum(c),c))
        for ix,c in enumerate(cases):
            if time.monotonic()>=stop:
                print('PARTIAL seed stage',h,c,dict(stats),'previous totals',dict(total),flush=True)
                return
            g,paths=raw(w,E,c)
            if not valid(g,True):
                continue
            status,W,k=search(g,paths,True,h*9587+ix,min(stop,time.monotonic()+0.55))
            stats['seed_'+status]+=1
            stats['cuts']+=k
            if status=='planar':
                for d in projected(w,E,c,W,paths,ix%37==0):
                    solved.add(canon(d))
            else:
                for d in I.product(*[(0,) if z==0 else (z,z-2) for z in c]):
                    if sum(d)>=4:
                        todo.add(canon(d))
        todo-=solved
        unknown=[]
        for i,c in enumerate(sorted(todo,key=lambda c:(sum(c),c))):
            if time.monotonic()>=stop:
                print('PARTIAL fallback',h,c,dict(stats),'remaining at most',len(todo)-i,
                      'unknown',unknown,'previous totals',dict(total),flush=True)
                return
            g,paths=raw(w,E,c)
            if not valid(g):
                continue
            st,W,k=search(g,paths,False,h*12309+i,min(stop,time.monotonic()+2))
            stats['direct_'+st]+=1
            stats['cuts']+=k
            if st=='UNSAT':
                print('UNRESTRICTED WITNESS UNSAT',w,E,c,'D* and map',exact_D(g),flush=True)
                return
            if st=='planar':
                solved.add(c)
            else:
                unknown.append(c)
        print('five-vertex core',h,dict(stats),'unknown',unknown,'elapsed',round(time.monotonic()-start,1),flush=True)
        total.update(stats)
    print('ten cores total',dict(total),flush=True)
run()
```
