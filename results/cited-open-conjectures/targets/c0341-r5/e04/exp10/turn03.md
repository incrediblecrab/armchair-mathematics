```python
import itertools as I
import json
from collections import Counter
from functools import lru_cache
import networkx as nx

def rebuild():
    def unique(bank, g):
        if not any(nx.is_isomorphic(g,h) for h in bank):
            bank.append(g)
    theta = nx.MultiGraph()
    theta.add_edges_from([(0,1)]*3)
    banks = {2:[theta]}
    for n in (4,6,8):
        out = []
        g = nx.MultiGraph()
        g.add_nodes_from(range(n))
        g.add_edges_from((0,j) for j in (1,2,3))
        def fill(i):
            if i == n:
                if nx.is_connected(g) and not list(nx.bridges(g)):
                    unique(out,g.copy())
                return
            for js in I.combinations([j for j in range(i+1,n) if g.degree(j)<3],3-g.degree(i)):
                g.add_edges_from((i,j) for j in js)
                fill(i+1)
                g.remove_edges_from((i,j) for j in js)
        fill(1)
        for h in banks[n-2]:
            for u,v in set(tuple(sorted(e)) for e in h.edges()):
                q=h.copy()
                q.remove_edge(u,v)
                q.add_edges_from([(u,n-2),(n-2,n-1),(n-2,n-1),(n-1,v)])
                unique(out,q)
        banks[n]=out
    targets=[]
    for n in (4,8):
        for g in banks[n]:
            E=sorted(tuple(sorted(e)) for e in g.edges())
            D=[[] for _ in range(n)]
            groups={}
            for j,(u,v) in enumerate(E):
                groups.setdefault((u,v),[]).append(j)
                D[u].append(2*j); D[v].append(2*j+1)
            aut=[]
            for p in nx.algorithms.isomorphism.MultiGraphMatcher(g,g).isomorphisms_iter():
                opts=[I.permutations(groups[tuple(sorted((p[u],p[v])))]) for u,v in groups]
                for images in I.product(*opts):
                    perm=[None]*len(E)
                    for src,dst in zip(groups.values(),images):
                        for i,j in zip(src,dst):
                            perm[i]=j
                    aut.append(perm)
            seen=set()
            for mask in range(1<<(n-1)):
                nxt={}
                for v,ds in enumerate(D):
                    d=ds[::-1] if ((mask<<1)>>v)&1 else ds
                    for a,b in zip(d,d[1:]+d[:1]):
                        nxt[a^1]=b
                vis=set(); faces=[]
                for d in range(2*len(E)):
                    if d not in vis:
                        f=[]
                        while d not in vis:
                            vis.add(d); f.append(d//2); d=nxt[d]
                        faces.append(tuple(sorted(f)))
                fs=tuple(sorted(faces))
                if len(fs)!=2+len(E)-n or fs in seen:
                    continue
                for p in aut:
                    seen.add(tuple(sorted(tuple(sorted(p[j] for j in f)) for f in fs)))
                targets.append((E,fs))
    return targets

try:
    with open("six_face_icosahedral_targets.json") as f:
        targets=json.load(f)
except FileNotFoundError:
    targets=rebuild()
print("sphere targets:",len(targets),flush=True)

# Work with individual primal edges, including each member of a parallel class.
def lengths(faces,m):
    inc=[frozenset(f) for f in faces]
    ends=[tuple(v for v,f in enumerate(inc) if j in f) for j in range(m)]
    assert all(len(e)==2 for e in ends)
    r=[9]*len(inc)
    L=[0]*m
    def rec(todo):
        if not todo:
            assert not any(r)
            yield tuple(L)
            return
        v,js=min(((v,inc[v]&todo) for v in range(len(r)) if inc[v]&todo),
                 key=lambda t:(len(t[1]),r[t[0]],t[0]))
        rest=todo-js; js=sorted(js)
        def alloc(pos):
            if pos==len(js):
                if r[v]==0:
                    yield from rec(rest)
                return
            j=js[pos]; u=sum(ends[j])-v
            hi=min(r[v],r[u])
            lo=r[v] if pos+1==len(js) else 0
            if not (inc[u] & (rest|set(js[pos+1:]))):
                lo=max(lo,r[u])
            for w in range(lo,hi+1):
                L[j]=w; r[u]-=w; r[v]-=w
                yield from alloc(pos+1)
                r[u]+=w; r[v]+=w
        yield from alloc(0)
    yield from rec(frozenset(range(m)))

def core_cycles(E,n):
    adj=[[] for _ in range(n)]
    for j,(u,v) in enumerate(E):
        adj[u].append((v,j)); adj[v].append((u,j))
    out=set()
    def dfs(s,v,visited,es):
        for u,j in adj[v]:
            if j in es:
                continue
            if u==s:
                out.add(tuple(sorted(es+(j,))))
            elif u>s and u not in visited:
                dfs(s,u,visited|{u},es+(j,))
    for s in range(n):
        dfs(s,s,{s},())
    return sorted(out,key=len)

T=[i for i in range(128) if i.bit_count()==3]
ALL=(1<<len(T))-1
WALK=[[1<<j for j in range(35)]]
one=[sum(1<<j for j,y in enumerate(T) if not x&y) for x in T]
@lru_cache(maxsize=32768)
def reach(L,dom):
    z=0
    while dom:
        b=dom&-dom; dom-=b
        z |= WALK[L][b.bit_length()-1]
    return z
WALK.append(one)
for L in range(2,10):
    WALK.append([reach(1,d) for d in WALK[-1]])
for L,row in enumerate(WALK):
    for i,x in enumerate(T):
        for j,y in enumerate(T):
            h=(x&y).bit_count()
            assert bool(row[i]>>j&1)==(h<=L//2 if L%2 else 3-h<=L//2)

def color(E,n,L):
    adj=[[] for _ in range(n)]
    for (u,v),w in zip(E,L):
        if w<6:
            adj[u].append((v,w)); adj[v].append((u,w))
    root=max(range(n),key=lambda v:len(adj[v]))
    d=[ALL]*n; d[root]=1
    def search(d,q):
        while q:
            u=q.pop()
            for v,w in adj[u]:
                z=d[v]&reach(w,d[u])
                if not z:
                    return None
                if z!=d[v]:
                    d[v]=z; q.append(v)
        vs=[v for v in range(n) if d[v]&(d[v]-1)]
        if not vs:
            return tuple(x.bit_length()-1 for x in d)
        v=min(vs,key=lambda v:(d[v].bit_count(),-len(adj[v])))
        opts=d[v]
        while opts:
            b=opts&-opts; opts-=b
            dd=d.copy(); dd[v]=b
            sol=search(dd,[v])
            if sol is not None:
                return sol
    return search(d,[root])

total=Counter()
bad=[]
for idx,(E,faces) in enumerate(targets):
    n=max(max(e) for e in E)+1
    cs=core_cycles(E,n)
    triples=[s for s in I.combinations(range(len(faces)),3) if 0 in s] if len(faces)==6 else []
    cuts=[tuple(j for j in range(len(E)) if sum(j in faces[i] for i in s)%2) for s in triples]
    stat=Counter()
    for L in lengths(faces,len(E)):
        stat["raw"]+=1
        assert all(sum(L[j] for j in f)==9 for f in faces)
        cut_ok=all(sum(L[j] for j in t)>=9 for t in cuts)
        cycle_ok=not any(w<9 and w%2 for w in (sum(L[j] for j in c) for c in cs))
        assert cut_ok==cycle_ok
        if not cycle_ok:
            continue
        stat["admissible"]+=1
        sol=color(E,n,L)
        if sol is None:
            bad.append((idx,E,faces,L))
            continue
        assert all((WALK[w][sol[u]]>>sol[v])&1 for (u,v),w in zip(E,L))
        # Each of the seven colors contributes one unit of rational branch mass.
        masses=Counter(sum(((T[s]>>b)&1)<<v for v,s in enumerate(sol)) for b in range(7))
        def mass(mask):
            return sum(q for S,q in masses.items() if S&mask==mask)
        assert mass(0)==7 and all(mass(1<<v)==3 for v in range(n))
        for (u,v),w in zip(E,L):
            h=mass((1<<u)|(1<<v))
            assert (h<=w//2 if w%2 else 3-h<=w//2)
        stat["certified"]+=1
    total.update(stat)
    print("map",idx,"raw/admissible/certified",*(stat[k] for k in ("raw","admissible","certified")),flush=True)
print("totals",dict(total),"integral failures",len(bad))
print("first failures for rational LP:",bad[:3])
assert total["raw"]==34177 and total["admissible"]==20115
```
