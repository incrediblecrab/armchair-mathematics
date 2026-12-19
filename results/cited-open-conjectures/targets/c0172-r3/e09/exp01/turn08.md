```python
import itertools as I
import random, time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool, WCNF
from pysat.examples.rc2 import RC2

def edge(x,y):
    return (x,y) if x<y else (y,x)

def dihedral(w):
    return [tuple(w[(i+s*j)%len(w)] for j in range(len(w)))
            for i in range(len(w)) for s in (1,-1)]

def inner_cores(q):
    cores=set()
    for G in nx.graph_atlas_g():
        if len(G)!=q or not nx.is_connected(G):
            continue
        E=tuple(sorted(edge(a,b) for a,b in G.edges))
        if sum(nx.triangles(G).values())!=3*(len(E)-q+1):
            continue
        R=[]
        for v in range(q):
            a,*rest=sorted(G[v])
            R.append([(a,)+t for t in I.permutations(rest)])
        for rot in I.product(*R):
            darts={(a,b) for v,row in enumerate(rot) for a,b in [(v,u) for u in row]}
            faces=[]
            while darts:
                a,b=next(iter(darts))
                w=[]
                while (a,b) in darts:
                    darts.remove((a,b))
                    w.append(a)
                    row=rot[b]
                    a,b=b,row[(row.index(a)+1)%len(row)]
                faces.append(w)
            if q-len(E)+len(faces)!=2:
                continue
            for i,w in enumerate(faces):
                if any(len(f)!=3 for j,f in enumerate(faces) if j!=i):
                    continue
                keys=[]
                for t in dihedral(w):
                    visible=list(dict.fromkeys(t))
                    for hidden in I.permutations(set(G)-set(t)):
                        f={u:j for j,u in enumerate(visible+list(hidden))}
                        keys.append((tuple(f[u] for u in t),
                                     tuple(sorted(edge(f[x],f[y]) for x,y in E))))
                cores.add(min(keys))
    return sorted(cores,key=lambda item:(len(item[0]),item))

def perms(w,E,q):
    ans=set()
    for p in dihedral(tuple(range(len(w)))):
        f=dict(zip(w,(w[i] for i in p)))
        if any(f[u]!=w[i] for u,i in zip(w,p)) or len(set(f.values()))!=len(f):
            continue
        hidden=sorted(set(range(q))-set(w))
        for t in I.permutations(hidden):
            d=f|dict(zip(hidden,t))
            if {edge(d[x],d[y]) for x,y in E}==set(E):
                ans.add(p)
                break
    return sorted(ans)

def graph_for(w,E,c,B,q):
    n=B+q
    g=[set() for _ in range(n)]
    def add(a,b):
        g[a].add(b)
        g[b].add(a)
    for i in range(B):
        add(i,(i+1)%B)
    for a,b in E:
        add(B+a,B+b)
    k=0
    for v,z in zip(w,c):
        for i in range(k,k+z+1):
            add(B+v,i%B)
        k+=z
    edges=[(a,b) for a,row in enumerate(g) for b in row if a<b]
    if len(edges)!=3*n-3-B or sum(len(g[a]&g[b]) for a,b in edges)!=3*(2*n-2-B):
        return
    cone=nx.Graph()
    cone.add_edges_from(edges)
    cone.add_edges_from((i,n) for i in range(B))
    assert nx.check_planarity(cone)[0]
    assert sum(nx.triangles(cone).values())==3*(2*(n+1)-4)
    return g

def flip(g,B):
    for a in range(B):
        b=(a+1)%B
        if len(g[a])==len(g[b])==3 and (g[a]&g[b])-set(range(B)):
            return
    outer={edge(i,(i+1)%B) for i in range(B)}
    n=len(g)
    def var(a,b):
        x,y=edge(a,b)
        return 1+x*n+y
    cnf=[]
    for v,row in enumerate(g):
        elig=[u for u in row if edge(v,u) not in outer]
        cnf.append([var(v,u) for u in elig])
        cnf.extend([-var(v,u),-var(v,w)] for u,w in I.combinations(elig,2) if w in g[u])
    with Solver(name='g4',bootstrap_with=cnf) as s:
        if s.solve():
            m=set(s.get_model())
            return [tuple(sorted({u}|(g[v]&g[u]))) for v in range(n)
                    for u in [next(t for t in g[v] if edge(v,t) not in outer and var(v,t) in m)]]

def Hgraph(n,E):
    H=nx.empty_graph(n)
    H.add_edges_from(E)
    return H

def union(W):
    return {edge(a,b) for t in W for a,b in I.combinations(t,2)}

def planar_witness(g,seed,deadline):
    n=len(g)
    pool=IDPool(start_from=1+n*n)
    eid=lambda e:1+n*e[0]+e[1]
    rows=[]
    clauses=[]
    for v in range(n):
        row=[]
        for t in I.combinations(sorted(g[v]),min(3,len(g[v]))):
            a=pool.id()
            es=tuple(I.combinations(t,2))
            row.append((a,t,es,sum(y in g[x] for x,y in es)))
            clauses.extend([-a,eid(e)] for e in es)
        ids=[x[0] for x in row]
        clauses.append(ids)
        if len(ids)>1:
            clauses.extend(CardEnc.atmost(ids,1,vpool=pool,encoding=EncType.seqcounter).clauses)
        rows.append(row)
    rng=random.Random(seed)
    forced=[row[0] for row in rows if len(row)==1]
    def propose(guarded):
        used={e for _,_,es,_ in forced for e in es}
        pref=[a for a,_,_,_ in forced]
        H=Hgraph(n,used) if guarded else None
        for v in sorted((v for v in range(n) if len(rows[v])>1),
                        key=lambda v:(len(rows[v]),rng.random())):
            key=lambda o:(sum(e not in used for e in o[2]),-o[3],rng.random())
            if not guarded:
                a,t,es,_=min(rows[v],key=key)
                used.update(es)
                pref.append(a)
                continue
            for a,t,es,_ in sorted(rows[v],key=key):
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
            pref=propose(cuts>0) if cuts<8 or cuts%4==0 else []
            if not s.solve(assumptions=pref):
                if not pref or not s.solve():
                    return 'UNSAT',None,cuts
            m=set(s.get_model())
            W=[next(t for a,t,es,_ in row if a in m) for row in rows]
            H=Hgraph(n,union(W))
            if nx.check_planarity(H)[0]:
                return 'planar',W,cuts
            K=nx.algorithms.planarity.get_counterexample(H)
            s.add_clause([-eid(edge(a,b)) for a,b in K.edges])
            cuts+=1
    return 'unfinished',None,cuts

def verify(g,W):
    assert len(W)==len(g)
    assert all(len(t)==len(set(t))==min(3,len(g[v])) and set(t)<=g[v] for v,t in enumerate(W))
    H=Hgraph(len(g),union(W))
    ok,emb=nx.check_planarity(H)
    assert ok
    emb.check_structure()
    X=lambda v,c:1+4*v+c
    clauses=[]
    for v in H:
        r=[X(v,c) for c in range(4)]
        clauses.append(r)
        clauses.extend([-a,-b] for a,b in I.combinations(r,2))
    for a,b in H.edges:
        clauses.extend([-X(a,c),-X(b,c)] for c in range(4))
    with Solver(name='g4',bootstrap_with=clauses) as s:
        assert s.solve()
        m=set(s.get_model())
        C=[next(c for c in range(4) if X(v,c) in m) for v in H]
    assert all(len({C[u] for u in row})>=min(3,len(row)) for row in g)
    return ''.join(map(str,C))

def exact_D(g):
    pool=IDPool()
    f=WCNF()
    X=lambda v,c:pool.id(('col',v,c))
    for v,row in enumerate(g):
        f.append([X(v,c) for c in range(4)])
        for a,b in I.combinations(range(4),2):
            f.append([-X(v,a),-X(v,b)])
        for j in range(1,min(3,len(row))+1):
            t=pool.id(('score',v,j))
            for small in I.combinations(range(4),j-1):
                f.append([-t]+[X(u,c) for u in row for c in range(4) if c not in small])
            f.append([t],weight=1)
    with RC2(f) as s:
        m=set(s.compute())
        C=[next(c for c in range(4) if X(v,c) in m) for v in range(len(g))]
        assert s.cost==sum(max(0,min(3,len(row))-len({C[u] for u in row})) for row in g)
        return s.cost,''.join(map(str,C))

def run():
    start=time.monotonic()
    stop=start+250
    q,B=5,14
    cores=inner_cores(q)
    print("Plane five-vertex cores (outer walk, inner edges):",list(enumerate(cores)),flush=True)
    total=Counter()
    best=None
    for h,(w,E) in enumerate(cores):
        group=perms(w,E,q)
        L=len(w)
        stats=Counter()
        unknown=[]
        for ix,bars in enumerate(I.combinations(range(1,B+L),L-1)):
            a=(0,)+bars+(B+L,)
            c=tuple(y-x-1 for x,y in zip(a,a[1:]))
            if any(tuple(c[i] for i in p)<c for p in group):
                continue
            if time.monotonic()>=stop:
                print('PARTIAL core',h,'next',c,'stats',dict(stats),'unfinished',unknown,
                      'previous completed totals',dict(total),'hardest solved',best,flush=True)
                return
            g=graph_for(w,E,c,B,q)
            if g is None:
                continue
            stats['valid']+=1
            W=flip(g,B)
            if W is None:
                stats['no_flip']+=1
                status,W,k=planar_witness(g,128237+h*101+ix,min(stop,time.monotonic()+3))
                stats['cuts']+=k
                if status=='UNSAT':
                    print('PLANAR WITNESS UNSAT',w,E,c,'D* and map',exact_D(g),flush=True)
                    return
                if status=='unfinished':
                    unknown.append((c,k))
                    continue
            else:
                k=0
                stats['flip']+=1
            C=verify(g,W)
            stats['certified']+=1
            if best is None or k>best[0]:
                best=(k,h,w,E,c,W,C)
        print('core',h,dict(stats),'unfinished',unknown,'elapsed',round(time.monotonic()-start,1),flush=True)
        total.update(stats)
    print('ORDER 19 BOUNDARY 14 TOTAL',dict(total),'hardest solved',best,flush=True)

run()
```
