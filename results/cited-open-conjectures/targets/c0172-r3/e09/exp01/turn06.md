```python
import ctypes, itertools as it, random, shutil, subprocess, tempfile, time
from collections import Counter
from pathlib import Path
import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool, WCNF
from pysat.solvers import Solver
from pysat.examples.rc2 import RC2

def graph(n, edges):
    h = nx.empty_graph(n)
    h.add_edges_from(divmod(e,n) for e in edges)
    return h

def planarity_backend(tmp):
    cc = shutil.which("g++")
    if cc:
        src = Path(tmp)/"planar.cc"
        lib = Path(tmp)/"planar.so"
        src.write_text(r'''
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
extern "C" int planar(int n,int m,const unsigned short* p) {
    using namespace boost;
    adjacency_list<vecS,vecS,undirectedS> g(n);
    for(int i=0;i<m;++i) add_edge(p[i]/n,p[i]%n,g);
    return boyer_myrvold_planarity_test(g);
}
''')
        r=subprocess.run([cc,"-O2","-std=c++17","-shared","-fPIC",str(src),"-o",str(lib)],
                         capture_output=True)
        if r.returncode==0:
            f=ctypes.CDLL(str(lib)).planar
            f.argtypes=[ctypes.c_int,ctypes.c_int,np.ctypeslib.ndpointer(dtype=np.uint16,ndim=1)]
            f.restype=ctypes.c_int
            def check(n,edges):
                buf=np.fromiter(edges,dtype=np.uint16)
                return bool(f(n,len(buf),buf))
            return check,"Boyer-Myrvold"
    return lambda n,E:nx.check_planarity(graph(n,E))[0],"NetworkX"

def pair(a,b):
    return (a,b) if a<b else (b,a)

def code(a,b,n):
    x,y=pair(a,b)
    return x*n+y

def symmetries(w,E):
    out=set()
    for k,d in it.product(range(len(w)),(1,-1)):
        p=tuple((k+d*j)%len(w) for j in range(len(w)))
        f=dict(zip(w,(w[t] for t in p)))
        if (all(f[x]==w[t] for x,t in zip(w,p)) and len(set(f.values()))==len(set(w))
                and {pair(f[x],f[y]) for x,y in E}==set(E)):
            out.add(p)
    return sorted(out)

def build(w,E,c,planar):
    B=sum(c)
    if B<4:
        return
    n=B+len(set(w))
    g=[set() for _ in range(n)]
    def add(a,b):
        g[a].add(b)
        g[b].add(a)
    for i in range(B):
        add(i,(i+1)%B)
    for x,y in E:
        add(B+x,B+y)
    marks=[]
    i=0
    for v,k in zip(w,c):
        for j in range(i,i+k+1):
            add(B+v,j%B)
        if k>=5:
            marks.append((B+v,(i+2)%B,(i+3)%B))
        i+=k
    ed=[(a,b) for a,row in enumerate(g) for b in row if a<b]
    if len(ed)!=3*n-3-B or sum(len(g[a]&g[b]) for a,b in ed)!=3*(2*n-2-B):
        return
    if not planar(n+1,[code(a,b,n+1) for a,b in ed]+[code(i,n,n+1) for i in range(B)]):
        return
    return g,B,marks

def flip(g,B):
    n=len(g)
    outer={code(i,(i+1)%B,n) for i in range(B)}
    clauses=[]
    for v,row in enumerate(g):
        r=[(u,1+code(v,u,n)) for u in row if code(v,u,n) not in outer]
        clauses.append([a for _,a in r])
        for (u,a),(w,b) in it.combinations(r,2):
            if w in g[u]:
                clauses.append([-a,-b])
    with Solver(name='g4',bootstrap_with=clauses) as s:
        if not s.solve():
            return
        model=set(s.get_model())
        ans=[]
        for v in range(n):
            u=next(u for u in g[v] if code(v,u,n) not in outer and code(v,u,n)+1 in model)
            ans.append(tuple(sorted({u}|(g[v]&g[u]))))
        return ans

def all_edges(W,n):
    return {code(a,b,n) for t in W for a,b in it.combinations(t,2)}

def witness(g,marks,planar,seed,deadline):
    n=len(g)
    banned=[set() for _ in g]
    for h,a,b in marks:
        banned[h].update((a,b))
    pool=IDPool(start_from=n*n+1)
    rows=[]
    clauses=[]
    for v in range(n):
        row=[]
        for t in it.combinations(sorted(g[v]-banned[v]),min(3,len(g[v]))):
            a=pool.id()
            es=tuple(code(x,y,n) for x,y in it.combinations(t,2))
            row.append((a,t,es,sum(y in g[x] for x,y in it.combinations(t,2))))
            clauses.extend([-a,1+e] for e in es)
        ids=[o[0] for o in row]
        clauses.append(ids)
        if len(ids)>1:
            clauses.extend(CardEnc.atmost(ids,1,vpool=pool,encoding=EncType.seqcounter).clauses)
        rows.append(row)
    rng=random.Random(seed)
    def prefix():
        used=set()
        pref=[]
        for v in sorted(range(n),key=lambda v:(len(rows[v]),rng.random())):
            if len(rows[v])==1:
                a,t,es,q=rows[v][0]
                used.update(es)
                pref.append(a)
                continue
            opts=sorted(rows[v],key=lambda o:(sum(e not in used for e in o[2]),-o[3],rng.random()))
            for a,t,es,q in opts:
                more=used.union(es)
                if len(more)==len(used) or planar(n,more):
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
            W=[next(t for a,t,es,q in row if a in m) for row in rows]
            edges=all_edges(W,n)
            if planar(n,edges):
                return 'planar',W,cuts
            K=nx.algorithms.planarity.get_counterexample(graph(n,edges))
            s.add_clause([-(1+code(x,y,n)) for x,y in K.edges])
            cuts+=1
    return 'unfinished',None,cuts

def color(g,W):
    n=len(g)
    edges=all_edges(W,n)
    clauses=[]
    def X(v,c):
        return 1+4*v+c
    for v in range(n):
        row=[X(v,c) for c in range(4)]
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in it.combinations(row,2))
    for a,b in map(lambda e:divmod(e,n),edges):
        clauses.extend([-X(a,c),-X(b,c)] for c in range(4))
    with Solver(name='g4',bootstrap_with=clauses) as s:
        assert s.solve()
        m=set(s.get_model())
        C=[next(c for c in range(4) if X(v,c) in m) for v in range(n)]
    assert all(len({C[u] for u in g[v]})>=min(3,len(g[v])) for v in range(n))
    return ''.join(map(str,C))

def optimum(g):
    f=WCNF()
    pool=IDPool()
    X=lambda v,c:pool.id(('col',v,c))
    for v,row in enumerate(g):
        f.append([X(v,c) for c in range(4)])
        for i,j in it.combinations(range(4),2):
            f.append([-X(v,i),-X(v,j)])
        for k in range(1,min(3,len(row))+1):
            t=pool.id(('threshold',v,k))
            for small in it.combinations(range(4),k-1):
                f.append([-t]+[X(u,c) for u in row for c in range(4) if c not in small])
            f.append([t],weight=1)
    with RC2(f) as s:
        m=set(s.compute())
        C=[next(c for c in range(4) if X(v,c) in m) for v in range(len(g))]
        assert s.cost==sum(max(0,min(3,len(r))-len({C[u] for u in r})) for r in g)
        return s.cost,C

def run(planar):
    start=time.monotonic()
    stop=start+241
    cores=[
        ('diamond',(0,1,2,3),((0,1),(1,2),(2,3),(0,3),(0,2))),
        ('paw',(0,1,2,0,3),((0,1),(1,2),(0,2),(0,3))),
        ('claw',(0,1,0,2,0,3),((0,1),(0,2),(0,3))),
        ('P4',(0,1,2,3,2,1),((0,1),(1,2),(2,3))),
    ]
    total=Counter()
    for name,w,E in cores:
        perms=symmetries(w,E)
        stats=Counter()
        unresolved=[]
        best=None
        solved=set()
        def canon(c):
            return min(tuple(c[i] for i in p) for p in perms)
        for ix,c in enumerate(it.product(range(7),repeat=len(w))):
            if c!=canon(c):
                continue
            if time.monotonic()>=stop:
                print('PARTIAL',name,'next',c,dict(stats),'unresolved',unresolved[:5],flush=True)
                return
            raw=build(w,E,c,planar)
            if raw is None:
                continue
            g,B,marks=raw
            n=len(g)
            stats['valid']+=1
            if marks:
                h,a,b=marks[0]
                assert g[a]=={(a-1)%B,(a+1)%B,h} and g[b]=={(b-1)%B,(b+1)%B,h}
                W=None
            else:
                W=flip(g,B)
            if W is not None:
                stats['flip']+=1
                cuts=0
            else:
                stats['no_flip']+=1
                status,W,cuts=witness(g,marks,planar,ix+19334,min(stop,time.monotonic()+3))
                stats['cuts']+=cuts
                if status!='planar':
                    if status=='UNSAT':
                        if marks:
                            st,W0,k=witness(g,[],planar,174231+ix,min(stop,time.monotonic()+10))
                        else:
                            st='UNSAT'
                        print('guarded failure',name,c,'unrestricted witness',st,
                              'D* and map',optimum(g),flush=True)
                        if st=='UNSAT':
                            return
                    unresolved.append((c,status))
                    continue
            assert all(len(t)==min(3,len(g[v])) and set(t)<=g[v] for v,t in enumerate(W))
            H=all_edges(W,n)
            assert planar(n,H)
            for h,a,b in marks:
                l,r=(a-1)%B,(b+1)%B
                assert len({l,a,b,r})==4 and all(len(g[z])==3 and h in g[z] for z in (l,a,b,r))
                assert set(W[h]).isdisjoint((a,b))
                assert sum(a in divmod(j,n) for j in H)==sum(b in divmod(j,n) for j in H)==3
                assert all(code(x,y,n) in H for x,y in [(h,a),(h,b),(l,b),(a,r)])
            C=color(g,W)
            solved.add(c)
            stats['certified']+=1
            stats['extensible']+=bool(marks)
            if best is None or cuts>best[0]:
                best=(cuts,c,W,C)
        exact19=Counter()
        for bars in it.combinations(range(1,15+len(w)),len(w)-1):
            z=(0,)+bars+(15+len(w),)
            c=tuple(b-a-1 for a,b in zip(z,z[1:]))
            if c!=canon(c) or build(w,E,c,planar) is None:
                continue
            exact19['valid']+=1
            reduced=canon(tuple(k if k<=6 else 5+(k%2==0) for k in c))
            if reduced in solved:
                exact19['certified']+=1
        print(name,dict(stats),'order19',dict(exact19),'unresolved',unresolved,
              'hardest',best,'seconds',round(time.monotonic()-start,1),flush=True)
        total.update(stats)
    print('All four-core families',dict(total),flush=True)

with tempfile.TemporaryDirectory() as tmp:
    planar,backend=planarity_backend(tmp)
    print('Planarity engine:',backend,flush=True)
    run(planar)
```
