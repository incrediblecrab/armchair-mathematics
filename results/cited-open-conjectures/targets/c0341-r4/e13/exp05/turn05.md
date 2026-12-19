```python
import itertools as it
import random, time, warnings
from collections import defaultdict, Counter, deque
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start=time.monotonic()
rng=random.Random(610038)
warnings.filterwarnings("ignore",message=".*hashes produced.*")
def edge(a,b): return (min(a,b),max(a,b))

def base():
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
    i,j,s,d=0,3,7,1
    mp={v:fs[i][(s+d*t)%13] for t,v in enumerate(fs[j])}
    for v in H:
        if v not in mp: mp[v]=len(H)+len(mp)-13
    return (nx.compose(H,nx.relabel_nodes(H,mp)),
            [f for k,f in enumerate(fs) if k!=i]+[[mp[v] for v in f] for k,f in enumerate(fs) if k!=j])

def alpha(G):
    g=G.copy(); bags=[]
    while g:
        v=min(g,key=lambda x:(g.degree(x),x))
        s=sorted(g[v]); bags.append([v]+s)
        g.add_edges_from(it.combinations(s,2)); g.remove_node(v)
    order={b[0]:i for i,b in enumerate(bags)}; pending=defaultdict(list)
    for i,b in enumerate(bags):
        pos={v:j for j,v in enumerate(b)}
        f=sum(1<<j for j,v in enumerate(b) if G.has_edge(b[0],v))
        val=[0]*(1<<len(b))
        for s,t in pending.pop(i,[]):
            proj=[pos[v] for v in s]
            for z in range(len(val)):
                val[z]+=t[sum(((z>>k)&1)<<j for j,k in enumerate(proj))]
        ans=[a if ((2*m)&f) else max(a,1+val[2*m+1]) for m,a in enumerate(val[::2])]
        if len(b)>1: pending[min(order[v] for v in b[1:])].append((b[1:],ans))
        else:
            assert i==len(bags)-1
            return ans[0]

def candidates(G,fs):
    inc=defaultdict(list)
    for i,f in enumerate(fs):
        for a,b in zip(f,f[1:]+f[:1]): inc[edge(a,b)].append(i)
    for (a,b),(i,j) in inc.items():
        def arc(f,s,t):
            k=f.index(s); sign=1 if f[(k+1)%13]!=t else -1
            p=[f[(k+sign*x)%13] for x in range(13)]
            assert p[0]==s and p[-1]==t
            return p[:-1]
        rim=arc(fs[i],a,b)+arc(fs[j],b,a)
        for k in range(1,12):
            u,v=rim[k],rim[k+12]
            if u==v or G.has_edge(u,v): continue
            r=rim[k:]+rim[:k]; f1=r[:13];f2=r[12:]+r[:1]
            if len(set(f1))!=13 or len(set(f2))!=13: continue
            yield (edge(a,b),edge(u,v)),[f1 if h==i else f2 if h==j else f for h,f in enumerate(fs)]

def even_short(G,s,t,cut=10):
    cur={s}
    for _ in range(cut//2):
        cur={b for a in cur for b in G[a]}
        cur={b for a in cur for b in G[a]}
        if t in cur: return True
    return False

def core(G,fs):
    inc=defaultdict(list)
    for i,f in enumerate(fs):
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
    dual=[]; adj=defaultdict(list)
    for i,p in enumerate(paths):
        pair=sorted(inc[edge(*p[:2])])
        assert len(set(pair))==2
        assert all(sorted(inc[edge(a,b)])==pair for a,b in zip(p,p[1:]))
        dual.append(pair)
        a,b,l=p[0],p[-1],len(p)-1
        adj[a].append((b,l,i)); adj[b].append((a,l,i))
    short=set()
    def dfs(s,u,seen,n,mask):
        for v,l,i in adj[u]:
            d=n+l; bit=1<<i
            if d>13 or mask&bit: continue
            if v==s:
                if d%2:
                    assert d==13
                    short.add(mask|bit)
            elif v>s and v not in seen and d<13:
                seen.add(v); dfs(s,v,seen,d,mask|bit); seen.remove(v)
    for u in adj: dfs(u,u,{u},0,0)
    faces={sum(1<<j for j,ab in enumerate(dual) if i in ab) for i in range(22)}
    assert len(faces)==22 and faces<=short
    return paths,dual,sorted(short-faces),adj

def hits(dual,sep):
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
    allh=suffix((1<<22)-1,2)
    good=[m for m in allh if all(m&c for c in sep)]
    n=len(allh); suffix.cache_clear()
    return n,good

def odd_residual(adj,f):
    col={}
    for s in adj:
        if s in col: continue
        col[s]=0; q=[s]
        while q:
            u=q.pop()
            for v,l,i in adj[u]:
                if (f>>i)&1: continue
                want=col[u]^(l&1)
                if v not in col: col[v]=want; q.append(v)
                elif col[v]!=want: return True
    return False

def map_sample(paths,choices,deadline):
    vs=sorted({v for p in paths for v in (p[0],p[-1])})
    ids={v:j*13+1 for j,v in enumerate(vs)}; first=13*len(vs)+1
    short=[]; long=[]
    for p in paths:
        l=len(p)-1
        short.append(sorted({(2*j-l)%13 for j in range(l+1)}))
        long.append(sorted({(2*j-l-2)%13 for j in range(l+3)}))
    remain=np.asarray(choices,dtype=np.uint64)
    fail=[]; wins=0; proofs=0
    with Solver(name='g3') as S:
        for v in vs:
            block=list(range(ids[v],ids[v]+13))
            S.add_clause(block)
            for x,y in it.combinations(block,2): S.add_clause([-x,-y])
        root=max(vs,key=lambda v:sum(v==p[0] or v==p[-1] for p in paths))
        S.add_clause([ids[root]])
        ref=next(v for v in vs if v!=root)
        S.add_clause([ids[ref]+i for i in range(7)])
        for i,p in enumerate(paths):
            for u,v in [(p[0],p[-1]),(p[-1],p[0])]:
                for a in range(13):
                    if len(short[i])<13:
                        S.add_clause([-(ids[u]+a),first+i]+[ids[v]+(a+d)%13 for d in short[i]])
                    if len(long[i])<13:
                        S.add_clause([-(ids[u]+a)]+[ids[v]+(a+d)%13 for d in long[i]])
        while len(remain) and time.monotonic()<deadline:
            f=int(remain[0])
            ass=[-(first+i) for i in range(len(paths)) if not ((f>>i)&1)]
            if not S.solve(assumptions=ass):
                fail.append(tuple(edge(*p[:2]) for i,p in enumerate(paths) if f>>i&1))
                remain=remain[1:]
                if len(fail)==1: break
                continue
            model=set(S.get_model())
            label={v:next(i for i in range(13) if ids[v]+i in model) for v in vs}
            need=0
            for i,p in enumerate(paths):
                d=(label[p[-1]]-label[p[0]])%13
                if d not in short[i]: need|=1<<i
                assert d in (long[i] if f>>i&1 else short[i])
            assert f&need==need
            nm=np.uint64(need); keep=(remain&nm)!=nm
            wins+=len(remain)-int(keep.sum()); proofs+=1; remain=remain[keep]
    return wins,proofs,fail

G,fs=base(); assert alpha(G)==56
moves=list(candidates(G,fs)); rng.shuffle(moves)
seen=set(); hashes=set(); cases=[]; disc=Counter()
for move,ff in moves:
    if move in seen: continue
    seen.add(move); rem,add=move
    Q=G.copy(); Q.remove_edge(*rem)
    if even_short(Q,*add): continue
    Q.add_edge(*add)
    h=nx.weisfeiler_lehman_graph_hash(Q,iterations=12)
    if h in hashes: continue
    hashes.add(h)
    A=alpha(Q); disc[A]+=1
    if A==56:
        assert nx.check_planarity(Q)[0]
        cases.append((move,Q,ff))
print("parent (0,3,7,1); distinct proposed moves, legal WL buckets, alpha histogram",len(seen),len(hashes),sorted(disc.items()),flush=True)
rng.shuffle(cases)
# Breadth pass first: deliberately keep only hits leaving an odd cycle intact.
tot=Counter(); outstanding=[]; nonmaps=[]
for j,(move,Q,ff) in enumerate(cases):
    if time.monotonic()>start+246: break
    paths,dual,sep,adj=core(Q,ff)
    n,good=hits(dual,sep)
    viable=[f for f in good if odd_residual(adj,f)]
    rng.shuffle(viable)
    sample=viable[:200]
    a,b,fail=map_sample(paths,sample,start+250)
    outstanding.append((move,paths,viable[a:] if not fail and a==len(sample) else []))
    tot.update(seeds=1,face=n,full=len(good),residual=len(viable),mapped=a,proofs=b)
    if fail:
        print("EXPLICIT NONMAP removed/added, F",move,fail[0],flush=True)
        nonmaps.append((move,fail[0]))
    if j<4 or j%20==19:
        print("flip",move,"separating13,face,full,residual,mapped",len(sep),n,len(good),len(viable),a,flush=True)
print("BREADTH",dict(tot),"nonmaps",len(nonmaps),flush=True)
# Use spare time to finish whole flips, smallest nonempty hit lists first.
done=[]; extra=0
for move,paths,left in sorted(outstanding,key=lambda x:len(x[-1])):
    if not left or time.monotonic()>start+276: continue
    a,b,fail=map_sample(paths,left,start+278)
    extra+=a
    if a==len(left): done.append(move)
    if fail: print("EXPLICIT NONMAP in completion",move,fail[0],flush=True)
print("additional verified C13 maps",extra,"newly completed flips",len(done),done[:8],flush=True)
```
