```python
import itertools as I
import random, time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool, WCNF
from pysat.examples.rc2 import RC2

word=(0,1,2,3,2,1)
core=((0,1),(1,2),(2,3))
L=len(word)
def edge(a,b):
    return (a,b) if a<b else (b,a)

sym=[]
for k,d in I.product(range(L),(1,-1)):
    p=tuple((k+d*j)%L for j in range(L))
    f=dict(zip(word,(word[i] for i in p)))
    if (len(set(f.values()))==4 and all(f[x]==word[i] for x,i in zip(word,p))
            and {edge(f[x],f[y]) for x,y in core}==set(core)):
        sym.append(p)
def canon(c):
    return min(tuple(c[i] for i in p) for p in sym)

def raw(c):
    B=sum(c)
    n=B+4
    g=[set() for _ in range(n)]
    def add(a,b):
        g[a].add(b)
        g[b].add(a)
    for i in range(B):
        add(i,(i+1)%B)
    for a,b in core:
        add(B+a,B+b)
    pos=0
    marks=[]
    for j,(k,v) in enumerate(zip(c,word)):
        for t in range(pos,pos+k+1):
            add(B+v,t%B)
        if k>=5:
            marks.append((j,B+v,(pos+2)%B,(pos+3)%B))
        pos+=k
    return g,marks

def valid(c):
    B=sum(c)
    if B<4:
        return False
    g,_=raw(c)
    n=len(g)
    E=[(a,b) for a,row in enumerate(g) for b in row if a<b]
    if len(E)!=3*n-3-B or sum(len(g[a]&g[b]) for a,b in E)!=3*(2*n-2-B):
        return False
    G=nx.Graph()
    G.add_edges_from(E)
    G.add_edges_from((i,n) for i in range(B))
    return nx.check_planarity(G)[0]

def cover(g,B):
    outer={edge(i,(i+1)%B) for i in range(B)}
    n=len(g)
    def var(v,u):
        a,b=edge(v,u)
        return 1+a*n+b
    cnf=[]
    for v,row in enumerate(g):
        eligible=[u for u in row if edge(u,v) not in outer]
        cnf.append([var(v,u) for u in eligible])
        cnf.extend([-var(v,u),-var(v,w)] for u,w in I.combinations(eligible,2) if w in g[u])
    with Solver(name='g4',bootstrap_with=cnf) as s:
        if not s.solve():
            return
        model=set(s.get_model())
        return [tuple(sorted({u}|(g[v]&g[u]))) for v in range(n)
                for u in [next(t for t in g[v] if edge(t,v) not in outer and var(t,v) in model)]]

def union(W):
    return {edge(x,y) for t in W for x,y in I.combinations(t,2)}

def check(n,E):
    H=nx.empty_graph(n)
    H.add_edges_from(E)
    return nx.check_planarity(H)[0]

def find(g,marks,seed,deadline):
    n=len(g)
    pool=IDPool(start_from=n*n+1)
    forbid=[set() for _ in g]
    for j,h,a,b in marks:
        forbid[h].update((a,b))
    rows=[]
    clauses=[]
    eid=lambda e:1+e[0]*n+e[1]
    for v in range(n):
        row=[]
        for t in I.combinations(sorted(g[v]-forbid[v]),min(3,len(g[v]))):
            a=pool.id()
            es=tuple(I.combinations(t,2))
            row.append((a,t,es,sum(y in g[x] for x,y in es)))
            clauses.extend([-a,eid(e)] for e in es)
        ids=[z[0] for z in row]
        clauses.append(ids)
        if len(ids)>1:
            clauses.extend(CardEnc.atmost(ids,1,vpool=pool,encoding=EncType.seqcounter).clauses)
        rows.append(row)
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
                return 'planar',W,cuts
            K=nx.algorithms.planarity.get_counterexample(H)
            s.add_clause([-eid(edge(x,y)) for x,y in K.edges])
            cuts+=1
    return 'unfinished',None,cuts

def exact_D(g):
    pool=IDPool()
    f=WCNF()
    X=lambda v,c:pool.id(('col',v,c))
    for v,row in enumerate(g):
        f.append([X(v,c) for c in range(4)])
        for c,d in I.combinations(range(4),2):
            f.append([-X(v,c),-X(v,d)])
        for j in range(1,min(3,len(row))+1):
            t=pool.id(('threshold',v,j))
            for small in I.combinations(range(4),j-1):
                f.append([-t]+[X(u,c) for u in row for c in range(4) if c not in small])
            f.append([t],weight=1)
    with RC2(f) as s:
        m=set(s.compute())
        C=[next(c for c in range(4) if X(v,c) in m) for v in range(len(g))]
        D=sum(max(0,min(3,len(row))-len({C[u] for u in row})) for row in g)
        assert s.cost==D
        return D,''.join(map(str,C))

def validate(g,W):
    assert len(g)==len(W)
    assert all(len(set(t))==len(t)==min(3,len(g[v])) and set(t)<=g[v] for v,t in enumerate(W))

def check_ports(g,B,W,marks):
    H=union(W)
    for j,h,a,b in marks:
        l,r=(a-1)%B,(b+1)%B
        assert len({l,a,b,r})==4
        assert all(g[i]=={(i-1)%B,(i+1)%B,h} for i in (l,a,b,r))
        assert not {a,b}.intersection(W[h])
        assert all(edge(x,y) in H for x,y in [(h,a),(h,b),(b,l),(a,r)])
        assert sum(a in e for e in H)==sum(b in e for e in H)==3

def descendants(c,W,marks):
    B=sum(c)
    n=B+4
    old=union(W)
    for mask in range(1<<len(marks)):
        d=list(c)
        fold={}
        for i,(j,h,a,b) in enumerate(marks):
            if mask>>i&1:
                d[j]-=2
                fold[a]=(b+1)%B
                fold[b]=(a-1)%B
        if sum(d)<4:
            continue
        assert all(edge(x,y) in old and y not in fold for x,y in fold.items())
        keep=[x for x in range(n) if x not in fold]
        labels={x:i for i,x in enumerate(keep)}
        p=[labels[fold.get(x,x)] for x in range(n)]
        A=[tuple(sorted(p[y] for y in W[x])) for x in keep]
        g,ports=raw(d)
        validate(g,A)
        minor={edge(p[x],p[y]) for x,y in old if p[x]!=p[y]}
        assert union(A)<=minor
        check_ports(g,sum(d),A,ports)
        yield tuple(d)

def run():
    start=time.monotonic()
    stop=start+246
    stats=Counter()
    solved=set()
    failures=[]
    best=None
    seeds=sorted((c for c in I.product((0,1,2,5,6),repeat=L)
                  if c==canon(c)),key=lambda c:(sum(c),c))
    for i,c in enumerate(seeds):
        if time.monotonic()>stop:
            print('PARTIAL seed',i,'of',len(seeds),'next',c,'stats',dict(stats),flush=True)
            return
        if not valid(c):
            continue
        stats['valid_seed']+=1
        g,marks=raw(c)
        if marks:
            W=None
        else:
            W=cover(g,sum(c))
        if W is None:
            stats['no_flip_seed']+=1
            status,W,k=find(g,marks,i+170715,min(stop,time.monotonic()+3))
            stats['cuts']+=k
            if status!='planar':
                if status=='UNSAT':
                    unstatus,uw,uk=find(g,[],i+1903,min(stop,time.monotonic()+12))
                    print('guarded failure',c,'unrestricted witness:',unstatus,'D* and map:',exact_D(g),flush=True)
                    if unstatus=='UNSAT':
                        print('explicit edges',[(v,u) for v in range(len(g)) for u in g[v] if v<u],flush=True)
                        return
                failures.append((c,status))
                continue
        else:
            stats['flip_seed']+=1
            k=0
        validate(g,W)
        assert check(len(g),union(W))
        check_ports(g,sum(c),W,marks)
        if best is None or k>best[0]:
            best=k,c,W
        for d in descendants(c,W,marks):
            solved.add(canon(d))
            stats['minor_checks']+=1
    missing=[]
    for c in I.product(range(7),repeat=L):
        if c==canon(c) and c not in solved and valid(c):
            missing.append(c)
    order19=Counter()
    for bars in I.combinations(range(1,15+L),L-1):
        a=(0,)+bars+(15+L,)
        c=tuple(y-x-1 for x,y in zip(a,a[1:]))
        if c!=canon(c) or not valid(c):
            continue
        reduced=canon(tuple(k if k<=6 else 5+int(k%2==0) for k in c))
        order19['valid']+=1
        order19['certified']+=int(reduced in solved)
    print('P4 all sizes: seed stats',dict(stats),'failures',failures,'distinct bounded templates certified',len(solved),
          'missing valid templates',len(missing),missing[:5],'order19',dict(order19),flush=True)
    k,c,W=best
    print('hardest seed',c,'cuts',k,'W',W,'unrestricted D* and map',exact_D(raw(c)[0]),
          'elapsed',round(time.monotonic()-start,1),flush=True)
run()
```
