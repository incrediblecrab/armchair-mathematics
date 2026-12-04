```python
import itertools as it
import time
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.solvers import Solver

L = nx.from_graph6_bytes(b"QhfBKWFAWD`B?bA@b?GCFK_Nw??")
ok, emb = nx.check_planarity(L)
assert ok and len(L) == 18
seen = set()
ori = [tuple(emb.traverse_face(a,b,seen)) for a in emb for b in emb[a] if (a,b) not in seen]
F = tuple(sorted(tuple(sorted(f)) for f in ori))
assert len(F) == len(set(F)) == 32 and all(len(f)==3 for f in F)
f0 = next(f for f in ori if tuple(sorted(f)) == F[0])
i = f0.index(min(f0))
if f0[(i+1)%3] != F[0][1]:
    ori = [f[::-1] for f in ori]
left = {(f[i],f[(i+1)%3]):tuple(sorted(f)) for f in ori for i in range(3)}
autos = list(nx.isomorphism.GraphMatcher(L,L).isomorphisms_iter())

def paths(k,deleted=None):
    starts = set(L) if deleted is None else set(L[deleted])
    maps = [m for m in autos if deleted is None or m[deleted]==deleted]
    def grow(p):
        if len(p)==k+1:
            orbit = [tuple(m[x] for x in p) for m in maps]
            if deleted is None: orbit += [q[::-1] for q in orbit]
            if p==min(orbit): yield p
        else:
            for x in sorted(L[p[-1]]):
                if x==deleted or x in p or any(L.has_edge(x,v) for v in p[:-1]): continue
                if deleted is not None and x in starts: continue
                yield from grow(p+(x,))
    for x in sorted(starts): yield from grow((x,))

def slit(p,deleted=None):
    fs = [f for f in F if deleted not in f]
    split = p[1:-1] if deleted is None else p[:-1]
    copies = {v:18+i for i,v in enumerate(split)}
    cuts = {tuple(sorted(ab)) for ab in zip(p,p[1:])}
    ren = {}
    for i,v in enumerate(p[:-1]):
        if v not in copies: continue
        loc = nx.Graph()
        loc.add_nodes_from(f for f in fs if v in f)
        for f,h in it.combinations(loc,2):
            edge = tuple(sorted(set(f)&set(h)))
            if len(edge)==2 and edge not in cuts: loc.add_edge(f,h)
        assert nx.number_connected_components(loc)==2
        keep = nx.node_connected_component(loc,left[v,p[i+1]])
        if i: assert left[p[i-1],v] in keep
        for f in loc:
            if f not in keep: ren[f,v] = copies[v]
    fs = tuple(sorted(tuple(sorted(ren.get((f,v),v) for v in f)) for f in fs))
    e = Counter(ab for f in fs for ab in it.combinations(f,2))
    g = nx.Graph()
    g.add_edges_from(e)
    r = nx.Graph()
    r.add_edges_from(ab for ab,k in e.items() if k==1)
    oldrim = set() if deleted is None else set(L[deleted])
    assert len(set(fs))==len(fs) and set(e.values()) <= {1,2}
    assert nx.is_connected(g) and nx.is_connected(r) and set(dict(r.degree()).values())=={2}
    assert len(g)-len(e)+len(fs)==1 and set(r)==oldrim|set(p)|set(copies.values())
    assert len(r)==len(oldrim)+2*(len(p)-1)
    return g,set(r),fs,set(split),set(copies.values())

@lru_cache(maxsize=10)
def inds(n): return np.arange(1<<(n-1),dtype=np.uint32)

def term(V,H,J):
    par = {v:v for v in V}
    def rt(v):
        while v!=par[v]: v=par[v]
        return v
    for a,b in J: par[rt(a)]=rt(b)
    roots = sorted({rt(v) for v in V})
    pos = {v:roots.index(rt(v)) for v in V}
    masks = {sum(1<<j for j in {pos[v] for v in h}) for h in H}
    if any(m.bit_count()<3 for m in masks): return 0
    I = inds(len(roots))
    good = np.ones(len(I),dtype=np.bool_)
    minimal = []
    for m in sorted(masks,key=int.bit_count):
        if any(s&m==s for s in minimal): continue
        minimal.append(m)
        t = I&m
        good &= (t!=0)&(t!=m)
    w = good.astype(np.int32)
    b = 1
    while b<len(w):
        t=w.reshape(-1,2*b)
        x,y=t[:,:b],t[:,b:]
        d=x-y
        x+=y
        y[:]=d
        b*=2
    if len(roots)<=21: total=int((w.astype(np.int64)**3).sum())
    else:
        vals,nums=np.unique(w,return_counts=True)
        total=sum(int(v)**3*int(k) for v,k in zip(vals,nums))
    c,r=divmod(total,len(w))
    assert r==0 and c>=0
    return c

def count(g,fs,mark):
    H=set(mark)
    touched={v for f in mark for v in f}
    P=set()
    for v in set(g)-touched:
        nb=tuple(sorted(g[v]))
        if len(nb)>=3: H.add(nb)
        if len(nb)==2: P.add(nb)
    c=sum((-1)**k*term(g,H,J) for k in range(len(P)+1) for J in it.combinations(sorted(P),k))
    assert c>=0
    return c

def cover(g,fs,deadline):
    # The master searches for a marking not covered by any coloring found so far.
    V=sorted(g)
    C={v:tuple(range(1+4*i,5+4*i)) for i,v in enumerate(V)}
    M={f:4*len(V)+1+i for i,f in enumerate(fs)}
    U={v:4*len(V)+len(M)+1+i for i,v in enumerate(V)}
    allflags=list(M.values())+list(U.values())
    nc=0
    with Solver(name='g4') as master, Solver(name='g4') as color:
        for v in V:
            inc=[M[f] for f in fs if v in f]
            master.add_clause([U[v]]+inc)
            for m in inc: master.add_clause([-U[v],-m])
            color.add_clause(list(C[v]))
            for a,b in it.combinations(C[v],2): color.add_clause([-a,-b])
            if len(g[v])>=3:
                for pair in it.combinations(range(4),2):
                    color.add_clause([-U[v]]+[C[w][j] for w in g[v] for j in pair])
            elif len(g[v])==2:
                a,b=g[v]
                for j in range(4): color.add_clause([-U[v],-C[a][j],-C[b][j]])
        color.add_clause([C[V[-1]][0]])
        for f in fs:
            for v,w in it.combinations(f,2):
                for i in range(4): color.add_clause([-M[f],-C[v][i],-C[w][i]])
        while master.solve():
            if time.monotonic()>deadline: return "unfinished",nc
            model=set(master.get_model())
            orig=[f for f in fs if M[f] in model]
            unt=[v for v in V if U[v] in model]
            assert set(unt)==set(V)-{v for f in orig for v in f}
            maxm=[f for f in fs if set(unt).isdisjoint(f)]
            req=[U[v] for v in unt]+[M[f] for f in maxm]
            def passed():
                mdl=set(color.get_model())
                c={v:next(i for i in range(4) if C[v][i] in mdl) for v in V}
                return ({M[f] for f in fs if len({c[v] for v in f})==3} |
                        {U[v] for v in V if len({c[w] for w in g[v]})>=min(3,len(g[v]))})
            if color.solve(assumptions=allflags):
                good=passed()
                assert len(good)==len(allflags)
            else:
                if not color.solve(assumptions=req):
                    return ("UNSAT",tuple(orig),count(g,fs,orig)),nc
                good=passed()
                for flag in allflags:
                    if flag not in good and color.solve(assumptions=sorted(good|{flag})):
                        new=passed()
                        assert good|{flag} <= new
                        good=new
            assert set(req)<=good
            clause=[a for a in allflags if a not in good]
            assert not model.intersection(clause)
            master.add_clause(clause)
            nc+=1
    return "all",nc

for k in (3,4,5,6):
    print("path orbits",k,"sphere",len(list(paths(k))),"L-4",len(list(paths(k,4))),flush=True)
rows=defaultdict(list)
cores=[]
for p in paths(3):
    g,r,fs,A,B=slit(p)
    assert len(g)==20
    def avoid(U): return tuple(f for f in fs if U.isdisjoint(f))
    cases={"bare":(), "all":fs, "protect rim":avoid(r),
           "protect low":avoid({v for v in g if len(g[v])<=3}),
           "protect split":avoid(A|B), "protect left":avoid(A), "protect right":avoid(B)}
    for side,other,name in ((A,B,"left only"),(B,A,"right only")):
        cases[name]=tuple(f for f in fs if side.intersection(f) and not other.intersection(f))
    cache={}
    for name,m in cases.items():
        if m not in cache: cache[m]=count(g,fs,m)
        rows[name].append((cache[m],p,len(m)))
        if not cache[m]: print("ZERO",p,m,flush=True)
    cores.append((p,g,fs))
for name,v in rows.items():
    print(name,"orbits",len(v),"pinned core min",min(v),"max",max(v),flush=True)
deadline=time.monotonic()+120
for p,g,fs in cores:
    status,n=cover(g,fs,deadline)
    print("all-marking coverage",p,status,"witnesses",n,flush=True)
    if status!="all": break
```
