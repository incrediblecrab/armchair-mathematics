```python
import itertools as I
from collections import Counter, defaultdict
from functools import lru_cache as cache
import networkx as nx
import numpy as np

P4=list(I.permutations(range(4)))
pairs=list(I.combinations(range(4),2))
@cache(None)
def reorders(m):
    return [sum(1<<sum(((s>>v)&1)<<i for i,v in enumerate(p)) for s in range(16) if m>>s&1) for p in P4]
def catalogue(k):
    q=2*k+1; groups=defaultdict(dict)
    for t in range(1,5):
        n=q*(t+1)+2; G=nx.cycle_graph(n)
        for i in range(1,t+1):
            for x in (-i,1-i): G.add_edge(x%n,(x+q*i+1)%n)
        N=[sum(1<<u for u in G[v]) for v in G]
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
            h=G.copy(); h.add_edges_from((n,v) for v in c)
            if nx.check_planarity(h)[0]: faces.append(s)
        @cache(None)
        def alpha(s):
            if not s: return 0
            b=s&-s
            return max(alpha(s^b),1+alpha((s^b)&~N[b.bit_length()-1]))
        full=(1<<n)-1; top=alpha(full)
        assert top==k*(t+1)+1
        for term in sorted({s for f in faces for s in I.combinations(sorted(f),4)}):
            free=full^sum(1<<v for v in term); m=0
            for z in range(16):
                used=ban=0
                for i,v in enumerate(term):
                    if z>>i&1: used|=1<<v; ban|=N[v]
                if not used&ban and z.bit_count()+alpha(free&~ban)==top: m|=1<<z
            D={}
            for i,j in pairs:
                a,b=term[i],term[j]
                lens=set()
                def walk(v,vis,d):
                    for u in G[v]:
                        if u==b: lens.add(d+1)
                        elif d+1<q-1 and u not in term and not vis>>u&1:
                            walk(u,vis|1<<u,d+1)
                walk(a,1<<a,0)
                D[i,j]=tuple(sorted(([1] if 1 in lens else [])+
                                     [min(xs) for e in (0,1) if (xs:=[l for l in lens if l>=2 and l%2==e])]))
            for p,h in zip(P4,reorders(m)):
                shape=tuple(D[tuple(sorted((p[i],p[j])))] for i,j in pairs)
                groups[h].setdefault(shape,(t,tuple(term[j] for j in p)))
        alpha.cache_clear()
    return groups

tr=[(x+4*y,y+4*z,z+4*x) for x,y,z in I.product(range(4),repeat=3)]
gl=[[sum(1<<j for j,s in enumerate(tr) if s[i]==z) for z in range(16)] for i in range(3)]
@cache(None)
def lift(i,m): return sum(gl[i][s] for s in range(16) if m>>s&1)
def empty(P):
    sub=np.zeros(65536,dtype=np.int32); sub[P]=1
    for bit in range(16):
        z=sub.reshape(-1,2,1<<bit); z[:,1]+=z[:,0]
    for a in P:
        x=lift(0,a)
        for b in P:
            y=x&lift(1,b); f=sum(1<<s for s,g in enumerate(gl[2]) if y&g)
            if sub[65535^f]: yield from ((a,b,c) for c in P if not c&f)

# In this relaxation a private-edge repair boosts EVERY nonunit primitive
# path in its block, even mutually disjoint paths. Direct edges cost two.
# Use all short odd closed walks with distinct intermediate seam vertices.
sp=list(I.combinations(range(6),2))
def demands(k,blocks):
    q=2*k+1; adj=[[] for _ in range(6)]; direct=set()
    for i,shape in enumerate(blocks):
        v=(2*i,2*i+1,(2*i+2)%6,(2*i+3)%6)
        for (a,b),lengths in zip(pairs,shape):
            x,y=sorted((v[a],v[b]))
            for d in lengths:
                if d==1:
                    if (x,y) in direct: continue
                    direct.add((x,y)); inc=1<<(12+sp.index((x,y)))
                else: inc=1<<(4*i)
                adj[x].append((y,d,inc)); adj[y].append((x,d,inc))
    ds={}
    for s in range(6):
        def walk(v,vis,length,mask):
            for u,d,inc in adj[v]:
                l=length+d
                if l>q: continue
                if u==s:
                    if l%2:
                        z=mask+inc
                        ds[z]=max(ds.get(z,0),(q+2-l)//2)
                elif u>s and not vis>>u&1 and l<q:
                    walk(u,vis|1<<u,l,mask+inc)
        walk(s,1<<s,0,0)
    # A two-step closed walk using the same direct edge twice is even.
    return ds

def smallrepair(k,ds):
    B=2*k-3
    cand=[(x,y,z,0) for x,y,z in I.product(range(B+1),repeat=3) if x+y+z==B]
    if B>=2:
        cand += [(x,y,z,1<<j) for x,y,z in I.product(range(B-1),repeat=3)
                 if x+y+z==B-2 for j in range(15)]
    for m,h in ds.items():
        a=m&15;b=m>>4&15;c=m>>8&15;e=m>>12
        cand=[r for r in cand if a*r[0]+b*r[1]+c*r[2]+bool(e&r[3])>=h]
        if not cand: return False
    return True

for k in (2,3):
    reps=catalogue(k); triples=list(empty(sorted(reps))); active={a for a,b,c in triples}
    shapes=sorted(set.union(*(set(reps[a]) for a in active))); idx={s:j for j,s in enumerate(shapes)}
    geom={p:[idx[s] for s in reps[p]] for p in active}
    T=set()
    for a,b,c in triples: T.update(I.product(geom[a],geom[b],geom[c]))
    print("k, empty triples, primitive metric shapes and triples:",k,len(triples),len(shapes),len(T),flush=True)
    act={}
    for i,s in enumerate(shapes):
        for a,b,h in I.product(range(2),repeat=3):
            p=(a,1^a,2+b,3^b) if h==0 else (2+b,3^b,a,1^a)
            # p gives the old coordinates read into the new slots
            act[i,a,b,h]=idx[tuple(s[pairs.index(tuple(sorted((p[u],p[v]))))] for u,v in pairs)]
    def orbit(g):
        o=set()
        for v in I.product(range(2),repeat=3):
            for h in range(2):
                r=tuple(act[g[i],v[i],v[(i+1)%3],h] for i in range(3))
                if h: r=r[::-1]
                for i in range(3): o.add(r[i:]+r[:i])
        return o
    unseen=T.copy(); total=Counter(); orbs=Counter(); examples=[]
    while unseen:
        x=unseen.pop(); o=orbit(x); assert o<=T
        unseen.difference_update(o)
        ds=demands(k,[shapes[i] for i in x]); ok=smallrepair(k,ds)
        total[ok]+=len(o); orbs[ok]+=1
        if ok and len(examples)<4:
            h=next(h for h in triples if all(x[i] in geom[h[i]] for i in range(3)))
            examples.append((h,[reps[p][shapes[j]] for p,j in zip(h,x)]))
    assert sum(total.values())==len(T)
    print("relaxed budget infeasible/feasible (ordered, orbits):",
          [(b,total[b],orbs[b]) for b in (False,True)],"survivor examples",examples,flush=True)
```
