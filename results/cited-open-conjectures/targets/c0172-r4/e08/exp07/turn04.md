```python
import itertools as it
import time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

L=nx.from_graph6_bytes(b"QhfBKWFAWD`B?bA@b?GCFK_Nw??")
ok,E=nx.check_planarity(L)
assert ok and len(L)==18
seen=set()
ori=[tuple(E.traverse_face(a,b,seen)) for a in E for b in E[a] if (a,b) not in seen]
F=tuple(sorted(tuple(sorted(f)) for f in ori))
f=next(f for f in ori if tuple(sorted(f))==F[0])
if f[(f.index(min(f))+1)%3]!=F[0][1]: ori=[f[::-1] for f in ori]
left={(f[i],f[(i+1)%3]):tuple(sorted(f)) for f in ori for i in range(3)}
autos=list(nx.isomorphism.GraphMatcher(L,L).isomorphisms_iter())
fa=[tuple(F.index(tuple(sorted(m[x] for x in f))) for f in F) for m in autos]
D=[[j for j,h in enumerate(F) if len(set(f)&set(h))==2] for f in F]

def disk(fs):
    fs=tuple(sorted(tuple(sorted(f)) for f in fs))
    e=Counter(x for f in fs for x in it.combinations(f,2))
    g=nx.Graph()
    g.add_edges_from(e)
    r=nx.Graph()
    r.add_edges_from(x for x,n in e.items() if n==1)
    assert len(set(fs))==len(fs) and set(e.values())<={1,2}
    assert nx.is_connected(g) and nx.is_connected(r) and set(dict(r.degree()).values())=={2}
    assert len(g)-len(e)+len(fs)==1
    return g,fs,set(r)

def strips():
    def grow(p,S):
        if len(p)>=2 and p==min(min(t,t[::-1]) for m in fa for t in [tuple(m[i] for i in p)]):
            yield p
        for j in D[p[-1]]:
            if len(set(F[j])-S)==1: yield from grow(p+(j,),S|set(F[j]))
    for i,f in enumerate(F):
        if i==min(m[i] for m in fa): yield from grow((i,),set(f))

def paths(deleted=None):
    starts=set(L) if deleted is None else set(L[deleted])
    maps=[m for m in autos if deleted is None or m[deleted]==deleted]
    def grow(p):
        if len(p)>=(3 if deleted is None else 2):
            orbit=[tuple(m[x] for x in p) for m in maps]
            if deleted is None: orbit += [q[::-1] for q in orbit]
            if p==min(orbit): yield p
        for x in sorted(L[p[-1]]):
            if x==deleted or x in p or any(L.has_edge(x,v) for v in p[:-1]): continue
            if deleted is not None and x in starts: continue
            yield from grow(p+(x,))
    for x in sorted(starts):
        if x==min(m[x] for m in maps): yield from grow((x,))

def slit(p,deleted):
    fs=[f for f in F if deleted not in f]
    split=p[1:-1] if deleted is None else p[:-1]
    copies={v:18+i for i,v in enumerate(split)}
    cuts={tuple(sorted(e)) for e in zip(p,p[1:])}
    ren={}
    for i,v in enumerate(p[:-1]):
        if v not in copies: continue
        loc=nx.Graph()
        loc.add_nodes_from(f for f in fs if v in f)
        for f,h in it.combinations(loc,2):
            edge=tuple(sorted(set(f)&set(h)))
            if len(edge)==2 and edge not in cuts: loc.add_edge(f,h)
        assert nx.number_connected_components(loc)==2
        keep=nx.node_connected_component(loc,left[v,p[i+1]])
        if i: assert left[p[i-1],v] in keep
        for f in loc:
            if f not in keep: ren[f,v]=copies[v]
    g,fs,r=disk(tuple(ren.get((f,v),v) for v in f) for f in fs)
    oldrim=set() if deleted is None else set(L[deleted])
    assert len(r)==len(oldrim)+2*(len(p)-1) and r==oldrim|set(p)|set(copies.values())
    return g,fs

def cover(g,fs,deadline):
    V=sorted(g)
    C={v:tuple(range(1+4*i,5+4*i)) for i,v in enumerate(V)}
    M={f:4*len(V)+1+i for i,f in enumerate(fs)}
    U={v:4*len(V)+len(M)+1+i for i,v in enumerate(V)}
    flags=list(M.values())+list(U.values())
    checks=0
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
        def witness():
            model=set(color.get_model())
            c={v:next(i for i in range(4) if C[v][i] in model) for v in V}
            good=({M[f] for f in fs if len({c[v] for v in f})==3} |
                  {U[v] for v in V if len({c[w] for w in g[v]})>=min(3,len(g[v]))})
            return good, ''.join(str(c[v]) for v in V)
        if color.solve(assumptions=flags):
            good,s=witness()
            assert good==set(flags)
            return "all",1,s
        while master.solve():
            if time.monotonic()>deadline: return "unfinished",checks,""
            model=set(master.get_model())
            unt={v for v in V if U[v] in model}
            orig=[f for f in fs if M[f] in model]
            assert unt==set(V)-{x for f in orig for x in f}
            req=[U[v] for v in unt]+[M[f] for f in fs if unt.isdisjoint(f)]
            if not color.solve(assumptions=req):
                return "ZERO",checks,tuple(f for f in fs if unt.isdisjoint(f))
            good,s=witness()
            for a in flags:
                if a not in good and color.solve(assumptions=sorted(good|{a})):
                    new,s=witness()
                    assert good|{a}<=new
                    good=new
            assert set(req)<=good
            clause=[a for a in flags if a not in good]
            assert not model.intersection(clause)
            master.add_clause(clause)
            checks+=1
    return "all",checks,""

start=time.monotonic()
for kind in ("L-4 slit","sphere slit","strip"):
    ps=list(strips() if kind=="strip" else paths(4 if kind=="L-4 slit" else None))
    size=lambda p: len(p)-(kind!="strip")
    print(kind,"orbit counts by length",sorted(Counter(map(size,ps)).items()),flush=True)
    total=Counter()
    for k in sorted(set(map(size,ps))):
        hist=Counter()
        hardest=None
        for p in (p for p in ps if size(p)==k):
            if kind=="strip":
                g,fs,r=disk(f for i,f in enumerate(F) if i not in p)
                assert len(g)==18 and len(r)==k+2
            else:
                g,fs=slit(p,4 if kind=="L-4 slit" else None)
            status,n,data=cover(g,fs,start+255)
            if status!="all":
                print("STOP",kind,p,g.number_of_nodes(),status,n,data,flush=True)
                raise SystemExit
            hist[n]+=1
            if hardest is None or n>hardest[0]: hardest=(n,p,data)
        total.update(hist)
        print(kind,k,"cover-size histogram",dict(sorted(hist.items())),"example",hardest,flush=True)
    print(kind,"total",dict(sorted(total.items())),"elapsed",round(time.monotonic()-start,1),flush=True)
```
