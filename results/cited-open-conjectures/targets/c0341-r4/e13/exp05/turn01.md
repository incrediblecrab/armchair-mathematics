```python
import os, tempfile, sys
work = tempfile.mkdtemp(prefix="odd-lift-")
source = r'''
import networkx as nx
import itertools as it
import random
from collections import defaultdict, deque

def control():
    G = nx.cycle_graph(4)
    faces = []
    for i in range(2):
        w,x = i,i+2
        a,b,y,c,d,z = range(len(G),len(G)+6)
        G.add_nodes_from((a,b,y,c,d,z))
        paths = {}
        def path(u,v,l):
            p = [u,*range(len(G),len(G)+l-1),v]
            nx.add_path(G,p)
            paths[u,v],paths[v,u] = p,p[::-1]
        for u,v,l in [(x,a,1),(x,b,1),(y,a,1),(y,b,1),(a,b,11),
                      (y,c,1),(y,d,1),(z,c,1),(z,d,1),(c,d,11),(z,w,7)]:
            path(u,v,l)
        for t in [(x,a,b),(y,b,a),(y,c,d),(z,d,c)]:
            faces.append(sum((paths[u,v][:-1] for u,v in zip(t,t[1:]+t[:1])),[]))
        for h,j,mid in [(c,a,(w+1)%4),(d,b,(w-1)%4)]:
            p = [w,z,h,y,j,x]
            faces.append(sum((paths[u,v][:-1] for u,v in zip(p,p[1:])),[])+[x,mid])
    assert (len(G),G.number_of_edges()) == (68,78)
    assert all(len(set(f))==len(f)==13 for f in faces)
    return G,faces

def double(i,j,s,d):
    H,fs=control()
    mp={v:fs[i][(s+d*t)%13] for t,v in enumerate(fs[j])}
    for v in H:
        if v not in mp:
            mp[v]=len(H)+len(mp)-13
    G=nx.compose(H,nx.relabel_nodes(H,mp))
    faces=[f for t,f in enumerate(fs) if t!=i]
    faces += [[mp[v] for v in f] for t,f in enumerate(fs) if t!=j]
    assert (len(G),G.number_of_edges(),len(faces))==(123,143,22)
    return G,faces

def edge(u,v):
    return (min(u,v),max(u,v))

def chains(G):
    seen=set()
    out=[]
    for u in G:
        if G.degree(u)==2: continue
        for v in G[u]:
            if edge(u,v) in seen: continue
            p=[u,v]
            while G.degree(p[-1])==2:
                p.append(next(x for x in G[p[-1]] if x!=p[-2]))
            seen.update(edge(a,b) for a,b in zip(p,p[1:]))
            out.append(p)
    assert len(seen)==G.number_of_edges()
    return out

def dual(G,faces):
    inc=defaultdict(list)
    for i,f in enumerate(faces):
        for u,v in zip(f,f[1:]+f[:1]):
            inc[edge(u,v)].append(i)
    assert all(len(a)==2 and len(set(a))==2 for a in inc.values())
    D=nx.Graph()
    for p in chains(G):
        u,v=inc[edge(*p[:2])]
        assert all(set(inc[edge(a,b)])=={u,v} for a,b in zip(p,p[1:]))
        if not D.has_edge(u,v): D.add_edge(u,v,reps=[])
        D[u][v]["reps"].append(edge(*p[:2]))
    return D

def cycles13(G):
    # On a shortest odd cycle the antipodal edge has both ends at distance 6.
    # Enumerate pairs of shortest paths, imposing the smallest root for uniqueness.
    cycles=set()
    for v in G:
        R=G.subgraph([u for u in G if u>=v])
        dist=nx.single_source_shortest_path_length(R,v,cutoff=6)
        for a,b in R.edges():
            if dist.get(a)!=6 or dist.get(b)!=6: continue
            for p in nx.all_shortest_paths(R,v,a):
                for q in nx.all_shortest_paths(R,v,b):
                    if set(p[1:]).isdisjoint(q[1:]):
                        t=p+q[:0:-1]+[v]
                        cycles.add(frozenset(edge(i,j) for i,j in zip(t,t[1:])))
    return sorted(cycles,key=lambda c:sorted(c))

def oddg(G):
    best=10**9
    for v in G:
        q=deque([(v,0,0)])
        seen={(v,0)}
        while q:
            u,p,d=q.popleft()
            if d+1>=best: continue
            for a in G[u]:
                t=(a,1-p)
                if t==(v,1):
                    best=d+1
                    break
                if t not in seen:
                    seen.add(t)
                    q.append((a,1-p,d+1))
    return best if best<10**9 else None

def lift(G,F):
    L=G.copy()
    for u,v in F:
        a=len(L)
        L.remove_edge(u,v)
        nx.add_path(L,[u,a,a+1,v])
    return L

class Price:
    # Bucket elimination. A separator assignment determines the two possible
    # child indices, depending on whether the eliminated vertex is selected.
    def __init__(self,G):
        g=G.copy()
        incoming=defaultdict(list)
        self.ops=[]
        while g:
            u=min(g,key=lambda x:(g.degree(x),x))
            S=sorted(g[u])
            g.add_edges_from(it.combinations(S,2))
            g.remove_node(u)
            pos={v:j+1 for j,v in enumerate(S)}
            pos[u]=0
            idx=[]
            for h,B in incoming.pop(u,[]):
                idx.append((h,[sum(((m>>pos[v])&1)<<j for j,v in enumerate(B))
                               for m in range(2<<len(S))]))
            forbid=sum(1<<j for j,v in enumerate(S) if G.has_edge(u,v))
            h=len(self.ops)
            self.ops.append((u,1<<len(S),forbid,idx))
            if S:
                # The host of this message is the first eliminated vertex in S;
                # attach provisionally after the complete ordering is known.
                incoming[None].append((h,S))
            # Determine next pivot now to transfer exactly the messages it needs.
            if g:
                nxt=min(g,key=lambda x:(g.degree(x),x))
                pending=incoming.pop(None,[])
                for item in pending:
                    incoming[nxt if nxt in item[1] else None].append(item)
        assert not incoming.get(None)
    def __call__(self,w):
        tab=[]
        for u,n,forbid,idx in self.ops:
            z=[0]*(2*n)
            for h,mapping in idx:
                old=tab[h]
                z=[a+old[j] for a,j in zip(z,mapping)]
            tab.append([z[2*m] if m&forbid else max(z[2*m],w[u]+z[2*m+1])
                        for m in range(n)])
        return tab[-1][0]

def sample_hits(D,rng,limit=500):
    trips=[(a,b,c) for b in sorted(D) for a,c in it.combinations(sorted(D[b]),2)]
    def matching(rem):
        if not rem: return []
        a=min(sorted(rem),key=lambda x:len(rem.intersection(D[x])))
        nbr=sorted(rem.intersection(D[a])); rng.shuffle(nbr)
        for b in nbr:
            sub=matching(rem-{a,b})
            if sub is not None: return [(a,b)]+sub
        return None
    seen=set()
    for _ in range(limit):
        p,q=rng.sample(trips,2)
        if set(p)&set(q): continue
        mat=matching(set(D)-set(p)-set(q))
        if mat is None: continue
        de=mat+list(zip(p,p[1:]))+list(zip(q,q[1:]))
        F=tuple(sorted(rng.choice(D[a][b]["reps"]) for a,b in de))
        if F not in seen:
            seen.add(F)
            yield F
'''
with open(os.path.join(work,"liftlab.py"),"x") as f:
    f.write(source)
sys.path.insert(0,work)
from liftlab import *
print("PRIVATE_MODULE",work,flush=True)
rng=random.Random(741906)
H,_=control()
assert Price(H)([1]*68)==31
print("Jones arithmetic (q, maximal m without facial squares, maximal winning t, required m+2t, maximal actual m+2t):",
      [(q,5*q,q-2,7*q,5*q+2*(q-2)) for q in (5,6,7)],flush=True)
seeds=[]
for _ in range(90):
    par=(rng.randrange(6),rng.randrange(6),rng.randrange(13),rng.choice([-1,1]))
    G,fs=double(*par)
    P=Price(G)
    if P([1]*123)!=56: continue
    assert nx.check_planarity(G)[0] and oddg(G)==13
    D=dual(G,fs)
    cs=cycles13(G)
    counts=[0,0,0]
    first=None
    for F in sample_hits(D,rng,350):
        counts[0]+=1
        if not all(not c.isdisjoint(F) for c in cs): continue
        counts[1]+=1
        R=G.copy(); R.remove_edges_from(F)
        if nx.is_bipartite(R): continue
        counts[2]+=1
        if first is None:
            L=lift(G,F)
            A=Price(L)([1]*len(L))
            assert nx.check_planarity(L)[0] and oddg(L)==15 and A==68
            assert oddg(R)>13
            first=(F,oddg(R),len(L),L.number_of_edges(),A,6*len(L)-13*A)
    print("seed",par,"13-cycles",len(cs),"dual-pattern samples/full hits/nonbipartite",counts,
          "first(F,residual oddg,n,m,A,margin)",first,flush=True)
    if first: seeds.append((par,first[0]))
    if len(seeds)>=5: break
with open(os.path.join(work,"sample.txt"),"x") as f:
    f.write(repr(seeds))
```
