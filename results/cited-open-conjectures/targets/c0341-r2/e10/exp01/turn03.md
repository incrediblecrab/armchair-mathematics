```python
import itertools as I, random
from collections import Counter, defaultdict, deque
from functools import lru_cache as cache
import networkx as nx
import numpy as np
from pysat.formula import WCNF, IDPool
from pysat.card import CardEnc
from pysat.examples.rc2 import RC2

@cache(None)
def block(k,t):
    q=2*k+1; n=q*(t+1)+2; g=nx.cycle_graph(n)
    for i in range(1,t+1):
        for x in (-i,1-i): g.add_edge(x%n,(x+q*i+1)%n)
    return g

@cache(None)
def engine(k,t):
    g=block(k,t); n=len(g); N=[sum(1<<u for u in g[v]) for v in g]
    @cache(None)
    def f(s):
        if not s: return 0
        b=s&-s
        return max(f(s^b),1+f((s^b)&~N[b.bit_length()-1]))
    def gen(s,m):
        if not s:
            yield m; return
        b=s&-s; a=s^b
        if f(a)==f(s): yield from gen(a,m)
        a &= ~N[b.bit_length()-1]
        if 1+f(a)==f(s): yield from gen(a,m|b)
    @cache(None)
    def tab(term):
        ans=[]; free=((1<<n)-1)^sum(1<<v for v in term)
        for z in range(16):
            used=ban=0
            for j,v in enumerate(term):
                if z>>j&1: used|=1<<v; ban|=N[v]
            ans.append(-100 if used&ban else z.bit_count()+f(free&~ban))
        return ans
    return list(gen((1<<n)-1,0)),tab

def faces(g):
    cycles=set()
    for a in g:
        def dfs(v,path):
            for u in g[v]:
                if u==a and len(path)>=3 and path[1]<v: cycles.add(tuple(sorted(path)))
                elif u>a and u not in path: dfs(u,path+[u])
        dfs(a,[a])
    ans=[]
    for c in sorted(cycles,key=len,reverse=True):
        if any(set(c)<=f for f in ans): continue
        h=g.copy(); h.add_edges_from((len(g),v) for v in c)
        if nx.check_planarity(h)[0]: ans.append(set(c))
    return ans

perm=list(I.permutations(range(4)))
index=[[sum(((s>>v)&1)<<i for i,v in enumerate(p)) for s in range(16)] for p in perm]
@cache(None)
def remap(m):
    return [sum(1<<h[s] for s in range(16) if m>>s&1) for h in index]
def profiles(k):
    groups=defaultdict(list); common={}; geom=defaultdict(set)
    for t in range(1,5):
        g=block(k,t); L=2*k+3; b=k*(t+1)+1; ms,tab=engine(k,t)
        dist={}
        for v in g:
            d={(v,0):0}; Q=deque(d)
            while Q:
                u,p=Q.popleft()
                for z in g[u]:
                    key=z,1-p
                    if key not in d: d[key]=1+d[u,p]; Q.append(key)
            assert d[v,1]>=L
            for u in g: dist[v,u]=tuple(min(L,d[u,p]) for p in (0,1))
        fours={s for F in faces(g) for s in I.combinations(sorted(F),4)}
        for s in sorted(fours):
            a=tab(s)
            m=sum(1<<j for j in range(16) if a[j]==b)
            nm=sum(1<<j for j in range(16) if a[j]>=b-1)
            for p,h,h1 in zip(perm,remap(m),remap(nm)):
                term=tuple(s[i] for i in p)
                groups[h].append((t,term))
                common[h]=common.get(h,65535)&h1
                geom[h].add(tuple(dist[x,y] for x,y in I.combinations(term,2)))
    return groups,common,geom

traces=[(x+4*y,y+4*z,z+4*x) for x,y,z in I.product(range(4),repeat=3)]
globs=[sum(1<<j for j,tr in enumerate(traces) if tr[i]==s) for i in range(3) for s in range(16)]
@cache(None)
def lift(i,m):
    return sum(globs[16*i+s] for s in range(16) if m>>s&1)
def empty(groups):
    P=sorted(groups); last=[lift(2,c) for c in P]
    # Subset zeta transform to skip pairs having no empty continuation.
    sub=np.zeros(65536,dtype=np.int32); sub[P]=1
    for bit in range(16):
        a=sub.reshape(-1,2,1<<bit); a[:,1]+=a[:,0]
    for a in P:
        x=lift(0,a)
        for b in P:
            y=x&lift(1,b)
            f=sum(1<<s for s in range(16) if y&globs[32+s])
            if sub[65535^f]:
                for c,z in zip(P,last):
                    if not y&z: yield a,b,c

def ring(k,config):
    g=nx.Graph(); tabs=[]
    for i,(t,term) in enumerate(config):
        h=block(k,t); mp={v:6+40*i+v for v in h}
        mp.update(zip(term,(2*i,2*i+1,(2*i+2)%6,(2*i+3)%6)))
        g.add_edges_from((mp[u],mp[v]) for u,v in h.edges())
        tabs.append(engine(k,t)[1](term))
    totals=[sum(tabs[i][s[i]] for i in range(3)) if all(tabs[i][s[i]]>=0 for i in range(3)) else -1 for s in traces]
    return g,totals

def cycles(g,L):
    ans=[]
    for a in range(6):
        def dfs(v,path):
            for u in g[v]:
                if u==a and len(path)>=3 and len(path)%2 and path[1]<v: ans.append(tuple(path))
                elif u>a and u not in path and len(path)+1<L: dfs(u,path+[u])
        dfs(a,[a])
    return ans
def repair(k,g):
    L=2*k+3; cs=cycles(g,L); W=WCNF(); ids=IDPool()
    ds=[([tuple(sorted((v,c[i-1]))) for i,v in enumerate(c)],(L-len(c))//2) for c in cs]
    es=sorted({e for d,h in ds for e in d})
    if not es: return 0,[],cs
    for u,v in es:
        for j in range(k):
            lit=ids.id((u,v,j)); W.append([-lit],weight=1+int(v<6))
            if j: W.append([-lit,ids.id((u,v,j-1))])
    for d,h in ds:
        lits=[ids.id((*e,j)) for e in d for j in range(k)]
        for cl in CardEnc.atleast(lits,bound=h,vpool=ids).clauses: W.append(cl)
    with RC2(W) as opt: model=set(opt.compute()); cost=int(opt.cost)
    vec=[(u,v,sum(ids.id((u,v,j)) in model for j in range(k))) for u,v in es]
    rd={(u,v):r for u,v,r in vec if r}
    assert cost==sum(r*(1+(v<6)) for (u,v),r in rd.items())
    assert all(sum(rd.get(e,0) for e in d)>=h for d,h in ds)
    return cost,[(*e,r) for e,r in rd.items()],cs

for k in (2,3):
    groups,common,geom=profiles(k)
    triples=list(empty(groups)); active={a for a,b,c in triples}
    def oneoff(h):
        m=[lift(i,p) for i,p in enumerate(h)]
        return any(lift(i,common[h[i]])&m[(i+1)%3]&m[(i+2)%3] for i in range(3))
    print("k, empty triples, not certified delta=1, metric types, ordered metric triples:",
          k,len(triples),sum(not oneoff(h) for h in triples),sum(len(geom[p]) for p in active),
          sum(len(geom[a])*len(geom[b])*len(geom[c]) for a,b,c in triples),flush=True)
    rng=random.Random(9162+k); hist=Counter(); best=None; n=0
    for attempt in range(2400):
        h=rng.choice(triples); conf=[rng.choice(groups[p]) for p in h]
        g,tot=ring(k,conf)
        if not nx.check_planarity(g)[0]: continue
        d=sum(k*(t+1)+1 for t,s in conf)-max(tot)
        C,vec,cs=repair(k,g); score=(2*k+1)*d-3-C; hist[d,C]+=1; n+=1
        if best is None or score>best[0]:
            best=(score,conf,h,max(tot),C,vec,sorted(Counter(map(len,cs)).items()),tot)
        if score>0 or n==120: break
    print("attempts, planar, (delta,C) histogram:",attempt+1,n,sorted(hist.items()))
    print("highest (score, terminals, profiles, M0, C, repair, short cycle histogram, 64 traces):",best,flush=True)
```

