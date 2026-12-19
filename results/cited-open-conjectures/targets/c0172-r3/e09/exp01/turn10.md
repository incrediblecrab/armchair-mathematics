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
    return (x,y) if x<y else (y,x)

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
def syms(w,E):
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
    n=B+5
    g=[set() for _ in range(n)]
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
    if len(E)!=3*n-3-B or sum(len(g[a]&g[b]) for a,b in E)!=3*(2*n-2-B):
        return False
    H=nx.Graph()
    H.add_edges_from(E)
    H.add_edges_from((i,n) for i in range(B))
    assert nx.check_planarity(H)[0]
    return True

def union(W):
    return {edge(x,y) for t in W for x,y in I.combinations(t,2)}

def planar(n,es):
    H=nx.empty_graph(n)
    H.add_edges_from(es)
    return nx.check_planarity(H)[0]

def deficit(g,C):
    return sum(max(0,min(3,len(row))-len({C[x] for x in row})) for row in g)

def opt(g):
    pool=IDPool()
    f=WCNF()
    X=lambda v,i:pool.id(('col',v,i))
    for v,row in enumerate(g):
        f.append([X(v,c) for c in range(4)])
        for c,d in I.combinations(range(4),2):
            f.append([-X(v,c),-X(v,d)])
        for j in range(1,min(3,len(row))+1):
            t=pool.id(('score',v,j))
            for small in I.combinations(range(4),j-1):
                f.append([-t]+[X(u,c) for u in row for c in range(4) if c not in small])
            f.append([t],weight=1)
    with RC2(f) as s:
        m=set(s.compute())
        C=[next(c for c in range(4) if X(v,c) in m) for v in range(len(g))]
        assert s.cost==deficit(g,C)
        return s.cost,''.join(map(str,C))

def search(g,paths,guard,seed,deadline):
    n=len(g)
    ban=[set() for _ in g]
    req=[[] for _ in g]
    if guard:
        for h,P in paths:
            if len(P)>=4:
                l,a,b,r=P[:4]
                ban[h].update(P[1:-1])
                req[l].append((a,h))
                req[r].append((b,h))
    pool=IDPool(start_from=n*n+1)
    eid=lambda e:1+e[0]*n+e[1]
    rows=[]
    clauses=[]
    for v in range(n):
        row=[]
        for t in I.combinations(sorted(g[v]-ban[v]),min(3,len(g[v]))):
            if any(x in t and h not in t for x,h in req[v]):
                continue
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
        H=nx.empty_graph(n)
        H.add_edges_from(used)
        for v in sorted((v for v in range(n) if len(rows[v])!=1),key=lambda v:(len(rows[v]),rng.random())):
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
            H=nx.empty_graph(n)
            H.add_edges_from(union(W))
            if nx.check_planarity(H)[0]:
                return 'planar',W,cuts
            K=nx.algorithms.planarity.get_counterexample(H)
            s.add_clause([-eid(edge(x,y)) for x,y in K.edges])
            cuts+=1
    return 'unfinished',None,cuts

def legal(g,W):
    return len(g)==len(W) and all(len(t)==len(set(t))==min(3,len(g[v])) and set(t)<=g[v]
                                 for v,t in enumerate(W))

def project(w,E,c,W,paths):
    old=union(W)
    inds=[i for i,z in enumerate(c) if z]
    n=sum(c)+5
    for bits in I.product((0,1),repeat=len(inds)):
        d=list(c)
        fold={}
        for i,k in zip(inds,bits):
            if k:
                l,a,b,r=paths[i][1][:4]
                fold[a]=r
                fold[b]=l
                d[i]-=2
        B=sum(d)
        if B<4:
            continue
        assert all(y not in fold and edge(x,y) in old for x,y in fold.items())
        keep=[x for x in range(n) if x not in fold]
        lab={x:i for i,x in enumerate(keep)}
        p=[lab[fold.get(x,x)] for x in range(n)]
        U=[tuple(p[y] for y in W[v]) for v in keep]
        g,after=raw(w,E,d)
        if not legal(g,U):
            assert not valid(g,B),('invalid contraction',c,d,W)
            continue
        H=union(U)
        assert H<={edge(p[x],p[y]) for x,y in old if p[x]!=p[y]}
        neighbors=[set() for _ in g]
        for x,y in H:
            neighbors[x].add(y)
            neighbors[y].add(x)
        for h,P in after:
            if len(P)<4:
                continue
            l,a,b,r=P[:4]
            assert len({l,a,b,r})==4 and g[a]=={l,b,h} and g[b]=={a,r,h}
            assert {r,h}<=neighbors[a] and len(neighbors[a])<=3
            assert {l,h}<=neighbors[b] and len(neighbors[b])<=3
        yield tuple(d)

def run():
    start=time.monotonic()
    stop=start+250
    total=Counter()
    for h,(w,E) in enumerate(cores):
        group=syms(w,E)
        canon=lambda c:min(tuple(c[i] for i in p) for p in group)
        stats=Counter()
        solved=set()
        failures=[]
        for ix,c in enumerate(I.product((0,3,4),repeat=len(w))):
            if sum(c)<4 or c!=canon(c):
                continue
            if time.monotonic()>=stop:
                print('PARTIAL',h,c,dict(stats),'failures',failures,'previous total',dict(total),flush=True)
                return
            g,paths=raw(w,E,c)
            if not valid(g,sum(c)):
                continue
            stats['valid_seed']+=1
            status,W,k=search(g,paths,True,10007*h+ix,min(stop,time.monotonic()+2))
            stats['guarded_'+status]+=1
            stats['cuts']+=k
            if status!='planar':
                if status=='UNSAT':
                    st,U,uk=search(g,paths,False,100000+ix,min(stop,time.monotonic()+5))
                    print('guarded UNSAT',h,c,'unrestricted witness',st,'D* and map',opt(g),flush=True)
                    if st=='UNSAT':
                        print('WITNESS COUNTEREXAMPLE',w,E,c,flush=True)
                        return
                failures.append((c,status))
                continue
            assert legal(g,W) and planar(len(g),union(W))
            for d in project(w,E,c,W,paths):
                solved.add(canon(d))
                stats['minor_checks']+=1
        stats['distinct_derived']=len(solved)
        print('five-vertex core',h,dict(stats),'unresolved',failures[:10],
              'elapsed',round(time.monotonic()-start,1),flush=True)
        total.update(stats)
    print('ten cores total',dict(total),flush=True)
run()
```
