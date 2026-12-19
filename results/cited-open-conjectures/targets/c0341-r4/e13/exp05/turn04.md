```python
import itertools as it
import time
from collections import defaultdict, Counter
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()

def edge(u,v):
    return (u,v) if u<v else (v,u)

def build(par):
    H=nx.cycle_graph(4); fs=[]
    for i in range(2):
        w,x=i,i+2
        a,b,y,c,d,z=range(len(H),len(H)+6)
        H.add_nodes_from((a,b,y,c,d,z)); P={}
        for u,v,h in [(x,a,1),(x,b,1),(y,a,1),(y,b,1),(a,b,11),
                      (y,c,1),(y,d,1),(z,c,1),(z,d,1),(c,d,11),(z,w,7)]:
            p=[u,*range(len(H),len(H)+h-1),v]
            nx.add_path(H,p); P[u,v]=p; P[v,u]=p[::-1]
        for t in [(x,a,b),(y,b,a),(y,c,d),(z,d,c)]:
            fs.append(sum((P[u,v][:-1] for u,v in zip(t,t[1:]+t[:1])),[]))
        for h,j,mid in [(c,a,(w+1)%4),(d,b,(w-1)%4)]:
            t=[w,z,h,y,j,x]
            fs.append(sum((P[u,v][:-1] for u,v in zip(t,t[1:])),[])+[x,mid])
    i,j,s,d=par
    mp={v:fs[i][(s+d*t)%13] for t,v in enumerate(fs[j])}
    for v in H:
        if v not in mp: mp[v]=len(H)+len(mp)-13
    G=nx.compose(H,nx.relabel_nodes(H,mp))
    faces=[f for t,f in enumerate(fs) if t!=i]
    faces += [[mp[v] for v in f] for t,f in enumerate(fs) if t!=j]
    assert (len(G),G.number_of_edges(),len(faces))==(123,143,22)
    assert nx.check_planarity(G)[0] and not nx.number_of_selfloops(G)
    return G,faces

def prepare(G,faces):
    inc=defaultdict(list)
    for i,f in enumerate(faces):
        for u,v in zip(f,f[1:]+f[:1]): inc[edge(u,v)].append(i)
    paths=[]; used=set()
    for u in sorted(G):
        if G.degree(u)==2: continue
        for v in sorted(G[u]):
            if edge(u,v) in used: continue
            p=[u,v]
            while G.degree(p[-1])==2:
                p.append(next(x for x in G[p[-1]] if x!=p[-2]))
            used.update(edge(a,b) for a,b in zip(p,p[1:]))
            paths.append(min(p,p[::-1]))
    paths.sort()
    assert len(used)==143 and len(paths)<=63
    dual=[]; ch={}
    for i,p in enumerate(paths):
        pair=sorted(inc[edge(*p[:2])])
        assert len(set(pair))==2
        for u,v in zip(p,p[1:]):
            assert sorted(inc[edge(u,v)])==pair
            ch[edge(u,v)]=i
        dual.append(pair)
    # Enumerate *all* short simple odd cycles, not just faces, directly.
    short=set()
    def dfs(root,u,seen,n,mask):
        for v in G[u]:
            if v==root and n>=3 and n%2:
                assert n==13, (root,u,n)
                short.add(mask | (1<<ch[edge(u,v)]))
            elif n<13 and v>root and v not in seen:
                seen.add(v)
                dfs(root,v,seen,n+1,mask | (1<<ch[edge(u,v)]))
                seen.remove(v)
    for v in G: dfs(v,v,{v},1,0)
    facemasks={sum(1<<j for j,ab in enumerate(dual) if i in ab) for i in range(22)}
    assert len(facemasks)==22 and facemasks<=short
    return paths,dual,sorted(short-facemasks)

def enumerate_pattern(dual,sep):
    # Exact covers by eight labeled-chain dual edges and two disjoint P3's.
    # A row contains its faces, selected chains, and whether it is a P3.
    adj=defaultdict(list); by=defaultdict(list)
    def row(vs,es,t):
        f=sum(1<<v for v in vs); m=sum(1<<e for e in es)
        for v in vs: by[v].append((f,m,t))
    for j,(a,b) in enumerate(dual):
        adj[a].append((b,j)); adj[b].append((a,j)); row((a,b),(j,),0)
    for v,ne in adj.items():
        for (a,e),(b,f) in it.combinations(ne,2):
            if a!=b: row((a,v,b),(e,f),1)
    @lru_cache(None)
    def suffix(rem,k):
        if not rem: return (0,) if k==0 else ()
        if rem.bit_count()<3*k: return ()
        v=(rem & -rem).bit_length()-1
        return tuple(m|s for f,m,t in by[v] if t<=k and rem&f==f
                     for s in suffix(rem^f,k-t))
    allhits=suffix((1<<22)-1,2)
    good=[m for m in allhits if all(m&c for c in sep)]
    assert len(set(good))==len(good)
    n=len(allhits); suffix.cache_clear()
    return n,good

def map_tests(paths,hits,deadline):
    # One SAT variable enables the +2 upgrade on a whole chain. After a
    # satisfying assignment, certify every hit containing the upgrades its
    # endpoint labels actually need, regardless of the SAT switch values.
    H=13
    vs=sorted({x for p in paths for x in (p[0],p[-1])})
    ids={v:j*H+1 for j,v in enumerate(vs)}
    first=H*len(vs)+1
    short=[]; long=[]
    for p in paths:
        l=len(p)-1
        short.append({(2*j-l)%H for j in range(l+1)})
        long.append({(2*j-l-2)%H for j in range(l+3)})
    remain=np.asarray(hits,dtype=np.uint64)
    fail=[]; wins=0; proofs=0; sizes=Counter()
    with Solver(name='g3') as S:
        for i,v in enumerate(vs):
            B=list(range(ids[v],ids[v]+H)); S.add_clause(B)
            for x,y in it.combinations(B,2): S.add_clause([-x,-y])
        S.add_clause([ids[vs[0]]])
        for i,p in enumerate(paths):
            u,v=p[0],p[-1]
            for a in range(H):
                for b in range(H):
                    d=(b-a)%H
                    if d not in short[i]:
                        S.add_clause([-(ids[u]+a),-(ids[v]+b)]+
                                     ([first+i] if d in long[i] else []))
        while len(remain) and time.monotonic()<deadline:
            f=int(remain[0])
            ass=[-(first+i) for i in range(len(paths)) if not (f>>i)&1]
            if not S.solve(assumptions=ass):
                fail.append(f); remain=remain[1:]
                continue
            model=set(S.get_model())
            label={v:next(i for i in range(H) if ids[v]+i in model) for v in vs}
            need=0
            for i,p in enumerate(paths):
                d=(label[p[-1]]-label[p[0]])%H
                if d not in short[i]: need|=1<<i
                assert d in (long[i] if f>>i&1 else short[i])
            assert f&need==need
            nm=np.uint64(need)
            keep=remain&nm!=nm
            wins+=len(remain)-int(keep.sum()); proofs+=1; sizes[need.bit_count()]+=1
            remain=remain[keep]
    def reps(f):
        return tuple(edge(*p[:2]) for i,p in enumerate(paths) if f>>i&1)
    return wins,proofs,sorted(sizes.items()),len(fail),[reps(f) for f in fail[:2]],len(remain)

pars=[(3,1,2,-1),(3,3,2,1),(2,3,9,1),(0,3,7,1),(2,1,10,-1),(3,4,2,-1)]
jobs=[]
for par in pars:
    G,fs=build(par)
    paths,dual,sep=prepare(G,fs)
    n,hits=enumerate_pattern(dual,sep)
    print("ENUM",par,"chains,nonfacial13,all-patterns,full-hits",len(paths),len(sep),n,len(hits),flush=True)
    jobs.append((par,paths,hits))
for j,(par,paths,hits) in enumerate(jobs):
    budget=max(0,(start+275-time.monotonic())/(len(jobs)-j))
    result=map_tests(paths,hits,time.monotonic()+budget)
    print("MAP",par,"certified,distinct-proofs,proof-size-hist,nonmaps,first-nonmap-F,untested",
          result,flush=True)
```
