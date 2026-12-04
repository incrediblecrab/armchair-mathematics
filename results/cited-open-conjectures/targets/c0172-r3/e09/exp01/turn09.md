```python
import itertools as I
import random, time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool, WCNF
from pysat.examples.rc2 import RC2

w=(0,1,0,2,3,4,3,2)
core=((0,1),(0,2),(2,3),(3,4))
q,L=5,len(w)
def edge(a,b):
    return min(a,b),max(a,b)

sym=[]
for k,d in I.product(range(L),(1,-1)):
    p=tuple((k+d*j)%L for j in range(L))
    f=dict(zip(w,(w[i] for i in p)))
    if (len(set(f.values()))==q and all(f[x]==w[i] for x,i in zip(w,p))
            and {edge(f[x],f[y]) for x,y in core}==set(core)):
        sym.append(p)
def canon(c):
    return min(tuple(c[i] for i in p) for p in sym)

def raw(c):
    B=sum(c)
    n=B+q
    g=[set() for _ in range(n)]
    def add(a,b):
        g[a].add(b)
        g[b].add(a)
    for i in range(B):
        add(i,(i+1)%B)
    for a,b in core:
        add(B+a,B+b)
    paths=[]
    i=0
    for v,z in zip(w,c):
        path=tuple(j%B for j in range(i,i+z+1))
        paths.append((B+v,path))
        for a in path:
            add(B+v,a)
        i+=z
    return g,paths

def valid(c):
    B=sum(c)
    if B<4:
        return False
    g,_=raw(c)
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

def check(n,E):
    H=nx.empty_graph(n)
    H.add_edges_from(E)
    return nx.check_planarity(H)[0]

def verify(g,W):
    assert len(W)==len(g) and all(len(t)==len(set(t))==min(3,len(g[v])) and set(t)<=g[v]
                                  for v,t in enumerate(W))

def direct(g):
    pool=IDPool()
    f=WCNF()
    X=lambda v,i:pool.id(('col',v,i))
    for v,row in enumerate(g):
        f.append([X(v,i) for i in range(4)])
        for a,b in I.combinations(range(4),2):
            f.append([-X(v,a),-X(v,b)])
        for j in range(1,min(3,len(row))+1):
            t=pool.id(('threshold',v,j))
            for small in I.combinations(range(4),j-1):
                f.append([-t]+[X(u,i) for u in row for i in range(4) if i not in small])
            f.append([t],weight=1)
    with RC2(f) as s:
        m=set(s.compute())
        C=[next(i for i in range(4) if X(v,i) in m) for v in range(len(g))]
        assert s.cost==sum(max(0,min(3,len(row))-len({C[u] for u in row})) for row in g)
        return s.cost,''.join(map(str,C))

def search(g,paths,guard,seed,deadline):
    n=len(g)
    ban=[set() for _ in g]
    req=[[] for _ in g]
    if guard:
        for h,P in paths:
            if len(P)<4:
                continue
            l,a,b,r=P[:4]
            ban[h].update(P[1:-1])
            req[l].append((a,h))
            req[r].append((b,h))
    rows=[]
    clauses=[]
    pid=IDPool(start_from=1+n*n)
    eid=lambda e:1+e[0]*n+e[1]
    for v,row in enumerate(g):
        opts=[]
        for t in I.combinations(sorted(row-ban[v]),min(3,len(row))):
            if any(x in t and h not in t for x,h in req[v]):
                continue
            a=pid.id()
            es=tuple(I.combinations(t,2))
            opts.append((a,t,es,sum(y in g[x] for x,y in es)))
            clauses.extend([-a,eid(e)] for e in es)
        ids=[o[0] for o in opts]
        clauses.append(ids)
        if len(ids)>1:
            clauses.extend(CardEnc.atmost(ids,1,vpool=pid,encoding=EncType.seqcounter).clauses)
        rows.append(opts)
    rng=random.Random(seed)
    def prefix():
        used=set()
        pref=[]
        for v in sorted(range(n),key=lambda v:(len(rows[v]),rng.random())):
            opts=rows[v]
            if len(opts)==1:
                a,t,es,_=opts[0]
                used.update(es)
                pref.append(a)
                continue
            for a,t,es,_ in sorted(opts,key=lambda o:(sum(e not in used for e in o[2]),-o[3],rng.random())):
                more=used.union(es)
                if len(more)==len(used) or check(n,more):
                    used=more
                    pref.append(a)
                    break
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
                verify(g,W)
                return 'planar',W,cuts
            K=nx.algorithms.planarity.get_counterexample(H)
            s.add_clause([-eid(edge(a,b)) for a,b in K.edges])
            cuts+=1
    return 'unfinished',None,cuts

def project(c,W,paths,mask):
    B=sum(c)
    d=list(c)
    fold={}
    for i,(h,P) in enumerate(paths):
        if mask>>i&1:
            l,a,b,r=P[:4]
            fold[a]=r
            fold[b]=l
            d[i]-=2
    if sum(d)<4:
        return
    keep=[x for x in range(B+q) if x not in fold]
    label={v:i for i,v in enumerate(keep)}
    p=[label[fold.get(x,x)] for x in range(B+q)]
    U=[tuple(p[y] for y in W[v]) for v in keep]
    g,after=raw(d)
    if len({(i,(i+1)%sum(d)) for i in range(sum(d))})!=sum(d):
        return
    old=union(W)
    assert all(edge(x,y) in old for x,y in fold.items())
    minor={edge(p[x],p[y]) for x,y in old if p[x]!=p[y]}
    if not all(set(t)<=g[v] and len(set(t))==min(3,len(g[v])) for v,t in enumerate(U)):
        assert not valid(d),('failed projection on valid disk',c,d,W)
        return
    verify(g,U)
    H=union(U)
    assert H<=minor
    for h,P in after:
        if len(P)<4:
            continue
        l,a,b,r=P[:4]
        assert a not in U[h] and b not in U[h]
        assert g[a]=={l,b,h} and g[b]=={a,r,h}
        assert all(z in H for z in [edge(a,r),edge(h,a),edge(b,l),edge(h,b)])
        assert sum(a in z for z in H)<=3 and sum(b in z for z in H)<=3
    return tuple(d)

def run():
    start=time.monotonic()
    stop=start+250
    stats=Counter()
    solved=set()
    failed=[]
    best=None
    for ix,c in enumerate(I.product((0,3,4),repeat=L)):
        if c!=canon(c) or not valid(c):
            continue
        if time.monotonic()>stop:
            print('PARTIAL seed',c,dict(stats),'failures',failed[:10],flush=True)
            return
        stats['valid_seed']+=1
        g,paths=raw(c)
        status,W,k=search(g,paths,True,12822+ix,min(stop,time.monotonic()+1.1))
        stats['guarded_'+status]+=1
        stats['cuts']+=k
        if status!='planar':
            failed.append((c,status))
            continue
        if best is None or k>best[0]:
            best=k,c,W
        pos=[i for i,z in enumerate(c) if z]
        for bits in I.product((0,1),repeat=len(pos)):
            mask=sum(bit<<i for bit,i in zip(bits,pos))
            d=project(c,W,paths,mask)
            if d is not None:
                solved.add(canon(d))
                stats['contraction_checks']+=1
    missing=[]
    for bars in I.combinations(range(1,14+L),L-1):
        a=(0,)+bars+(14+L,)
        c=tuple(y-x-1 for x,y in zip(a,a[1:]))
        if c!=canon(c) or not valid(c):
            continue
        stats['valid_order19']+=1
        reduced=canon(tuple(z if z<5 else 3+int(z%2==0) for z in c))
        if reduced in solved:
            stats['order19_derived']+=1
        else:
            missing.append(c)
    print('P5 seed search + order19',dict(stats),'guard failures',len(failed),failed[:8],
          'order19 remaining',len(missing),missing[:5],flush=True)
    hard=(1,2,2,1,2,2,2,2)
    for ix,c in enumerate(dict.fromkeys([hard]+missing)):
        if time.monotonic()>stop:
            break
        g,paths=raw(c)
        st,W,k=search(g,paths,False,22191+ix,min(stop,time.monotonic()+3))
        if st=='UNSAT':
            print('UNRESTRICTED WITNESS UNSAT',c,'D* and map',direct(g),flush=True)
            return
        stats['individual_'+st]+=1
        if c==hard:
            print('previous timeout:',c,st,'W',W,'D* and map',direct(g),flush=True)
    print('overall',dict(stats),'bounded templates reached',len(solved),'hardest guarded seed',best,
          'seconds',round(time.monotonic()-start,1),flush=True)
run()
```
