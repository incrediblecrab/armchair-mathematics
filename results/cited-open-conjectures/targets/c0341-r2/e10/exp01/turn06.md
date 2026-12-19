```python
import itertools as I
from collections import Counter, defaultdict
from functools import lru_cache as memo
import networkx as nx
import numpy as np

k=3; q=7; L=9
perms=list(I.permutations(range(4)))
pairs=list(I.combinations(range(4),2)); seams=list(I.combinations(range(6),2))
def pi(p):
    return tuple(pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs)
pidx={p:pi(p) for p in perms}
@memo(None)
def reorders(m):
    return [sum(1<<sum(((s>>v)&1)<<i for i,v in enumerate(p)) for s in range(16) if m>>s&1) for p in perms]
graphs={}; groups=defaultdict(set); raw=defaultdict(list)
for t in range(1,5):
    n=q*(t+1)+2; G=nx.cycle_graph(n)
    for i in range(1,t+1):
        for x in (-i,1-i): G.add_edge(x%n,(x+q*i+1)%n)
    graphs[t]=G
    cycles=set()
    for a in G:
        def dfs(v,path):
            for u in G[v]:
                if u==a and len(path)>=3 and path[1]<v: cycles.add(tuple(sorted(path)))
                elif u>a and u not in path: dfs(u,path+[u])
        dfs(a,[a])
    faces=[]
    for c in sorted(cycles,key=len,reverse=True):
        s=set(c)
        if any(s<=f for f in faces): continue
        H=G.copy(); H.add_edges_from((n,v) for v in c)
        if nx.check_planarity(H)[0]: faces.append(s)
    N=[sum(1<<u for u in G[v]) for v in G]
    @memo(None)
    def alpha(s):
        if not s: return 0
        b=s&-s
        return max(alpha(s^b),1+alpha((s^b)&~N[b.bit_length()-1]))
    full=(1<<n)-1; top=alpha(full)
    assert top==3*(t+1)+1
    for term in sorted({s for f in faces for s in I.combinations(sorted(f),4)}):
        free=full^sum(1<<v for v in term); m=0
        for z in range(16):
            ban=used=0
            for i,v in enumerate(term):
                if z>>i&1: used|=1<<v; ban|=N[v]
            if not used&ban and z.bit_count()+alpha(free&~ban)==top: m|=1<<z
        D=[]
        for i,j in pairs:
            a,b=term[i],term[j]; lens=set()
            def walk(v,vis,d):
                for u in G[v]:
                    if u==b: lens.add(d+1)
                    elif d+1<6 and u not in term and not vis>>u&1: walk(u,vis|1<<u,d+1)
            walk(a,1<<a,0)
            D.append(tuple(sorted(([1] if 1 in lens else [])+
                                  [min(ls) for e in (0,1) if (ls:=[l for l in lens if l>=2 and l%2==e])])))
        for p,h in zip(perms,reorders(m)):
            shape=tuple(D[j] for j in pidx[p])
            groups[h].add(shape); raw[shape].append((t,term,p,h))
    alpha.cache_clear()

tr=[(x+4*y,y+4*z,z+4*x) for x,y,z in I.product(range(4),repeat=3)]
gl=[[sum(1<<j for j,s in enumerate(tr) if s[i]==z) for z in range(16)] for i in range(3)]
@memo(None)
def lift(i,m): return sum(gl[i][s] for s in range(16) if m>>s&1)
P=sorted(groups); sub=np.zeros(65536,dtype=np.int32); sub[P]=1
for bit in range(16):
    z=sub.reshape(-1,2,1<<bit); z[:,1]+=z[:,0]
triples=[]
for a in P:
    x=lift(0,a)
    for b in P:
        y=x&lift(1,b); f=sum(1<<s for s,g in enumerate(gl[2]) if y&g)
        if sub[65535^f]: triples.extend((a,b,c) for c in P if not c&f)
assert len(triples)==25016
active={a for a,b,c in triples}
shapes=sorted(set.union(*(groups[h] for h in active))); idx={s:j for j,s in enumerate(shapes)}
geom={h:[idx[s] for s in groups[h]] for h in active}
T=set()
for a,b,c in triples: T.update(I.product(geom[a],geom[b],geom[c]))
assert len(T)==93008
act={}
for i,s in enumerate(shapes):
    for a,b,h in I.product(range(2),repeat=3):
        p=(a,1^a,2+b,3^b) if h==0 else (2+b,3^b,a,1^a)
        act[i,a,b,h]=idx[tuple(s[j] for j in pidx[p])]
def orbit(g):
    o=set()
    for v in I.product(range(2),repeat=3):
        for h in range(2):
            r=tuple(act[g[i],v[i],v[(i+1)%3],h] for i in range(3))
            if h: r=r[::-1]
            for i in range(3): o.add(r[i:]+r[:i])
    return o

def junctions(i):
    return (2*i,2*i+1,(2*i+2)%6,(2*i+3)%6)
def relaxed(x):
    adj=[[] for _ in range(6)]; direct=set()
    for i,typ in enumerate(x):
        v=junctions(i)
        for (a,b),lengths in zip(pairs,shapes[typ]):
            u,w=sorted((v[a],v[b]))
            for d in lengths:
                if d==1:
                    if (u,w) in direct: continue
                    direct.add((u,w)); inc=1<<(12+seams.index((u,w)))
                else: inc=1<<(4*i)
                adj[u].append((w,d,inc)); adj[w].append((u,d,inc))
    ds={}
    for s in range(6):
        def walk(v,vis,length,mask):
            for u,d,inc in adj[v]:
                l=length+d
                if l>q: continue
                if u==s:
                    if l%2: ds[mask+inc]=max(ds.get(mask+inc,0),(L-l)//2)
                elif u>s and not vis>>u&1 and l<q: walk(u,vis|1<<u,l,mask+inc)
        walk(s,1<<s,0,0)
    cand=[(*v,-1) for v in I.product(range(4),repeat=3) if sum(v)==3]
    cand += [(*v,seams.index(e)) for v in I.product(range(2),repeat=3) if sum(v)==1 for e in direct]
    for m,h in ds.items():
        a=m&15;b=m>>4&15;c=m>>8&15;e=m>>12
        cand=[r for r in cand if a*r[0]+b*r[1]+c*r[2]+(r[3]>=0 and (e>>r[3])&1)>=h]
        if not cand: break
    return cand
todo=[]; size=0
while T:
    x=T.pop(); o=orbit(x); T.difference_update(o)
    cand=relaxed(x)
    if cand: todo.append((x,len(o),cand)); size+=len(o)
assert (len(todo),size)==(21,912)
print("remaining orbits, relaxed budget allocations:",len(todo),sum(len(c) for x,o,c in todo),flush=True)

# Enumerate locally obtainable primitive metrics after private-edge repairs.
# Only non-direct paths of original length <=6 can enter a short odd walk.
# A support is the set of listed paths lengthened by a single private edge.
@memo(None)
def pathdata(t,term):
    G=graphs[t]; n=len(G); termset=set(term); base=[]; supp=defaultdict(int)
    for j,(i,h) in enumerate(pairs):
        a,b=term[i],term[h]
        def dfs(v,path):
            for u in G[v]:
                if u==b and len(path)>=2:
                    pathbit=1<<len(base); base.append((2*j+len(path)%2,len(path)))
                    for s,w in zip(path,path[1:]+(b,)): supp[min(s,w),max(s,w)] |= pathbit
                elif u not in termset and u not in path and len(path)<6: dfs(u,path+(u,))
        dfs(a,(a,))
    bymask={s:e for e,s in supp.items()}
    supports=[]
    for s in sorted(bymask,key=int.bit_count,reverse=True):
        if not any(s&v==s for v,e in supports): supports.append((s,bymask[s]))
    return base,supports

def insert(front,v,rep):
    if v in front or any(all(a>=b for a,b in zip(w,v)) for w in front): return
    for w in list(front):
        if all(a>=b for a,b in zip(v,w)): del front[w]
    front[v]=rep

@memo(None)
def local(t,term,budget):
    base,supp=pathdata(t,term); front={}
    for choice in I.combinations_with_replacement(range(len(supp)),budget) if supp else [()]:
        d=[L]*12
        ms=[supp[j][0] for j in choice]
        for j,(a,l) in enumerate(base):
            d[a]=min(d[a],l+2*sum(m>>j&1 for m in ms))
        insert(front,tuple(d),tuple(supp[j][1] for j in choice))
    return front
@memo(None)
def options(typ,budget):
    s=shapes[typ]; front={}
    if not budget:
        vec=tuple(min([L]+[l for l in s[j] if l>1 and l%2==p]) for j in range(6) for p in (0,1))
        t,term,order,h=next(r for r in raw[s] if r[3] in active)
        return {vec:(t,tuple(term[j] for j in order),h,())}
    for t,term,order,h in raw[s]:
        if h not in active: continue
        perm=pidx[order]
        for v,ed in local(t,term,budget).items():
            w=tuple(v[2*j+b] for j in perm for b in (0,1))
            insert(front,w,(t,tuple(term[j] for j in order),h,ed))
    return front
def odd_ok(x,vec,which):
    adj=[[] for _ in range(6)]
    for i,typ in enumerate(x):
        v=junctions(i)
        for j,(a,b) in enumerate(pairs):
            u,w=sorted((v[a],v[b])); lengths=list(vec[i][2*j:2*j+2])
            if 1 in shapes[typ][j]: lengths.append(1+2*int(which==seams.index((u,w))))
            for d in lengths:
                if d<=q: adj[u].append((w,d)); adj[w].append((u,d))
    for s in range(6):
        def bad(v,vis,length):
            for u,d in adj[v]:
                l=length+d
                if l<=q and ((u==s and l%2) or (u>s and not vis>>u&1 and l<q and bad(u,vis|1<<u,l))): return True
            return False
        if bad(s,1<<s,0): return False
    return True

hist=Counter(); ex=[]; tests=0
for x,o,cand in todo:
    ok=False
    for alloc in cand:
        opts=[options(j,r) for j,r in zip(x,alloc)]
        for vec in I.product(*opts):
            tests+=1
            if odd_ok(x,vec,alloc[3]):
                ok=True
                if len(ex)<4: ex.append((x,alloc,[(opts[i][vec[i]]) for i in range(3)]))
                break
        if ok: break
    hist[ok,"orbits"]+=1; hist[ok,"ordered"]+=o
print("exact local Pareto metrics (union across profiles, hence optimistic for a fixed triple):",
      "tested combinations",tests,"status",dict(hist),"survivors",ex,flush=True)
```
