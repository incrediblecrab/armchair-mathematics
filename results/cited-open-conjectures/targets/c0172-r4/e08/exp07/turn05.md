```python
import itertools as it
import time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

# Extend the same slit experiment to simple paths with chords. Such turns
# can expose degree-two copies; a failed proper witness is not a zero.
start = time.monotonic()
L = nx.from_graph6_bytes(b"QhfBKWFAWD`B?bA@b?GCFK_Nw??")
ok,E = nx.check_planarity(L)
assert ok and len(L)==18
seen=set()
ori=[tuple(E.traverse_face(a,b,seen)) for a in E for b in E[a] if (a,b) not in seen]
F=tuple(sorted(tuple(sorted(f)) for f in ori))
f=next(f for f in ori if tuple(sorted(f))==F[0])
if f[(f.index(min(f))+1)%3]!=F[0][1]: ori=[f[::-1] for f in ori]
turn={(f[i],f[(i+1)%3]):(f[(i+2)%3],F.index(tuple(sorted(f)))) for f in ori for i in range(3)}
autos=list(nx.isomorphism.GraphMatcher(L,L).isomorphisms_iter())
adj=[tuple(sorted(L[v])) for v in range(18)]
wedges={}
for v in L:
    for a,b in it.permutations(adj[v],2):
        q=a
        repl=[]
        while q!=b:
            q,j=turn[v,q]
            repl.append((j,F[j].index(v)))
        wedges[a,v,b]=tuple(repl)

def paths(k,d):
    maps=[tuple(m[i] for i in range(18)) for m in autos if d is None or m[d]==d]
    rim=set() if d is None else set(adj[d])
    rootmin=[min(m[x] for m in maps) for x in range(18)]
    rootmaps=[[m for m in maps if m[x]==rootmin[x]] for x in range(18)]
    def grow(p,used,stab):
        if len(p)==k+1:
            if d is None:
                if rootmin[p[-1]]<p[0]: return
                if rootmin[p[-1]]==p[0]:
                    rev=p[::-1]
                    if any(tuple(m[x] for x in rev)<p for m in rootmaps[p[-1]]): return
            yield p
            return
        for x in adj[p[-1]]:
            if used>>x&1 or x in rim or x==d or any(m[x]<x for m in stab): continue
            yield from grow(p+(x,),used|(1<<x),[m for m in stab if m[x]==x])
    for v in sorted(rim if d is not None else L):
        if rootmin[v]==v:
            yield from grow((v,),1<<v,rootmaps[v])

def slit(p,d):
    fs=[list(f) for f in F]
    split=p[1:-1] if d is None else p[:-1]
    incoming=p[:-2] if d is None else (d,)+p[:-2]
    outgoing=p[2:] if d is None else p[1:]
    for i,(a,v,b) in enumerate(zip(incoming,split,outgoing,strict=True)):
        for j,t in wedges[a,v,b]: fs[j][t]=18+i
    fs=tuple(tuple(sorted(f)) for orig,f in zip(F,fs) if d not in orig)
    es=Counter(e for f in fs for e in it.combinations(f,2))
    N={}
    for a,b in es:
        N.setdefault(a,set()).add(b)
        N.setdefault(b,set()).add(a)
    rim={}
    for (a,b),m in es.items():
        assert m in (1,2)
        if m==1:
            rim.setdefault(a,set()).add(b)
            rim.setdefault(b,set()).add(a)
    assert all(len(s)==2 for s in rim.values()) and len(N)-len(es)+len(fs)==1
    assert len(N)==18-(d is not None)+len(split)
    assert set(rim)==set(p)|set(range(18,18+len(split)))|(set() if d is None else set(adj[d]))
    rr=set()
    st=[next(iter(rim))]
    while st:
        x=st.pop()
        if x not in rr: rr.add(x); st.extend(rim[x]-rr)
    assert rr==set(rim)
    return N,fs

def cover(N,fs):
    V=sorted(N)
    C={v:tuple(range(4*i+1,4*i+5)) for i,v in enumerate(V)}
    M={f:4*len(V)+1+i for i,f in enumerate(fs)}
    U={v:4*len(V)+len(M)+1+i for i,v in enumerate(V)}
    flags=list(M.values())+list(U.values())
    def evaluate(s):
        mdl=set(s.get_model())
        c={v:next(i for i in range(4) if C[v][i] in mdl) for v in V}
        good=({M[f] for f in fs if len({c[x] for x in f})==3} |
              {U[v] for v in V if len({c[x] for x in N[v]})>=min(3,len(N[v]))})
        return good,''.join(str(c[v]) for v in V)
    with Solver(name='g4') as s:
        for v in V:
            s.add_clause(C[v])
            for a,b in it.combinations(C[v],2): s.add_clause([-a,-b])
            if len(N[v])>=3:
                for i,j in it.combinations(range(4),2):
                    s.add_clause([-U[v]]+[C[w][t] for w in N[v] for t in (i,j)])
            elif len(N[v])==2:
                a,b=N[v]
                for i in range(4): s.add_clause([-U[v],-C[a][i],-C[b][i]])
        s.add_clause([C[fs[0][0]][0]])
        for f in fs:
            for a,b in it.combinations(f,2):
                for i in range(4): s.add_clause([-M[f],-C[a][i],-C[b][i]])
        if s.solve(assumptions=flags+[C[fs[0][1]][1],C[fs[0][2]][2]]):
            good,word=evaluate(s)
            assert good==set(flags)
            return 1,word
        with Solver(name='g4') as master:
            for v in V:
                inc=[M[f] for f in fs if v in f]
                master.add_clause([U[v]]+inc)
                for m in inc: master.add_clause([-U[v],-m])
            n=0
            while master.solve():
                mdl=set(master.get_model())
                unt={v for v in V if U[v] in mdl}
                marks=[f for f in fs if unt.isdisjoint(f)]
                assert unt==set(V)-{x for f in fs if M[f] in mdl for x in f}
                req=[U[v] for v in unt]+[M[f] for f in marks]
                if not s.solve(assumptions=req): return 0,marks
                good,_=evaluate(s)
                for a in flags:
                    if a not in good and s.solve(assumptions=sorted(good|{a})):
                        new,_=evaluate(s)
                        assert good|{a}<=new
                        good=new
                bad=[a for a in flags if a not in good]
                assert set(req)<=good and not mdl.intersection(bad)
                master.add_clause(bad)
                n+=1
            return n,None

for d in (4,None):
    # A rim-to-interior path uses at most all non-rim surviving vertices
    # after its start. Sphere path lengths are extended as time permits.
    cap=17-len(adj[4]) if d==4 else 17
    for k in range(1 if d==4 else 2,cap+1):
        hist=Counter()
        chorded=0
        multi_example=None
        for p in paths(k,d):
            if time.monotonic()-start>245:
                print("partial",d,k,"hist",sorted(hist.items()),"chorded",chorded,
                      "first multi",multi_example,flush=True)
                raise SystemExit
            N,fs=slit(p,d)
            n,data=cover(N,fs)
            if n==0:
                print("ZERO lead: deleted",d,"path",p,"bounded faces",fs,
                      "marked faces",data,flush=True)
                raise SystemExit
            hist[n]+=1
            chorded+=any(p[j] in adj[p[i]] for i in range(len(p)) for j in range(i+2,len(p)))
            if n>1 and multi_example is None: multi_example=(p,n)
        print("complete: deleted",d,"length",k,"cover histogram",sorted(hist.items()),
              "chorded",chorded,"first multi",multi_example,"elapsed",
              round(time.monotonic()-start,1),flush=True)
        if not hist: break
```
