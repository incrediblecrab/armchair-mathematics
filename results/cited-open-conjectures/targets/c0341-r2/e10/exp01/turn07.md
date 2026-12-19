```python
import itertools as I, time
from functools import lru_cache as memo
from collections import defaultdict, Counter
import networkx as nx
import numpy as np

start=time.monotonic()
perm=list(I.permutations(range(4)))
tr=[(a+4*b,b+4*c,c+4*a) for a,b,c in I.product(range(4),repeat=3)]
gl=[[sum(1<<j for j,s in enumerate(tr) if s[i]==z) for z in range(16)] for i in range(3)]
@memo(None)
def lift(i,m): return sum(gl[i][s] for s in range(16) if m>>s&1)
@memo(None)
def reorder(m,p):
    return sum(1<<sum(((s>>v)&1)<<i for i,v in enumerate(p)) for s in range(16) if m>>s&1)
def edge(a,b): return (a,b) if a<b else (b,a)
def mapped(E,mp): return tuple(sorted(edge(mp[a],mp[b]) for a,b in E))
@memo(None)
def reorder_graph(E,p):
    mp=list(range(1+max(max(e) for e in E))) if E else []
    mp+=list(range(len(mp),4))
    mp[:4]=[p.index(i) for i in range(4)]
    return mapped(E,mp)

def tables(G):
    N=[sum(1<<u for u in G[v]) for v in G]; full=(1<<len(G))-1
    @memo(None)
    def alpha(s):
        if not s: return 0
        b=s&-s
        return max(alpha(s^b),1+alpha((s^b)&~N[b.bit_length()-1]))
    def tab(term):
        ans=[]; free=full^sum(1<<v for v in term)
        for z in range(16):
            used=ban=0
            for i,v in enumerate(term):
                if z>>i&1: used|=1<<v; ban|=N[v]
            ans.append(-100 if used&ban else z.bit_count()+alpha(free&~ban))
        return ans
    return alpha(full),tab

def catalogue(k):
    q=2*k+1; graphs={}; tabs={}; raw=[]; P=set()
    for t in range(1,5):
        n=q*(t+1)+2; G=nx.cycle_graph(n)
        for i in range(1,t+1):
            for x in (-i,1-i): G.add_edge(x%n,(x+q*i+1)%n)
        graphs[t]=G; top,tabs[t]=tables(G); assert top==k*(t+1)+1
        cycles=set()
        for a in G:
            def dfs(v,path):
                for u in G[v]:
                    if u==a and len(path)>=3 and path[1]<v: cycles.add(tuple(sorted(path)))
                    elif u>a and u not in path: dfs(u,path+[u])
            dfs(a,[a])
        faces=[]
        for c in sorted(cycles,key=len,reverse=True):
            f=set(c)
            if any(f<=g for g in faces): continue
            H=G.copy(); H.add_edges_from((n,v) for v in f)
            if nx.check_planarity(H)[0]: faces.append(f)
        for s in sorted({s for f in faces for s in I.combinations(sorted(f),4)}):
            m=sum(1<<j for j,v in enumerate(tabs[t](s)) if v==top)
            P.update(reorder(m,p) for p in perm); raw.append((t,s,m))
    P=sorted(P); sub=np.zeros(65536,dtype=np.int32); sub[P]=1
    for bit in range(16):
        z=sub.reshape(-1,2,1<<bit); z[:,1]+=z[:,0]
    triples=set()
    for a in P:
        x=lift(0,a)
        for b in P:
            y=x&lift(1,b); f=sum(1<<s for s,g in enumerate(gl[2]) if y&g)
            if sub[65535^f]: triples.update((a,b,c) for c in P if not c&f)
    active={a for a,b,c in triples}
    reps=defaultdict(dict)
    for t,s,m in raw:
        if not any(reorder(m,p) in active for p in perm): continue
        G=graphs[t]; n=len(G); ss=set(s); E=set()
        # Union of ALL primitive paths of length at most q-1. Every short
        # odd cycle crossing blocks is completely inside this union.
        for a in s:
            def dfs(v,path):
                for u in G[v]:
                    if u in path: continue
                    if u in ss:
                        if u>a: E.update(edge(x,y) for x,y in zip(path,path[1:]+(u,)))
                    elif len(path)<q-1: dfs(u,path+(u,))
            dfs(a,(a,))
        internal={v for e in E for v in e}-ss; best=None; bestmap=None
        for anchor in s:
            for sign in (-1,1):
                key=lambda v:(sign*(v-anchor))%n
                mp={v:j+4 for j,v in enumerate(sorted(internal,key=key))}
                mp.update({v:j for j,v in enumerate(sorted(s,key=key))})
                val=mapped(E,mp)
                if best is None or val<best: best=val; bestmap=mp
        bestmap.update({v:j for j,v in enumerate(s)}); E=mapped(E,bestmap)
        for p in perm:
            h=reorder(m,p)
            if h in active: reps[h].setdefault(reorder_graph(E,p),(t,tuple(s[i] for i in p)))
    return graphs,tabs,triples,reps

def make_ring(E):
    g=nx.Graph()
    for i,edges in enumerate(E):
        v=(2*i,2*i+1,(2*i+2)%6,(2*i+3)%6)
        loc=lambda u:v[u] if u<4 else 6+40*i+u
        g.add_edges_from((loc(a),loc(b)) for a,b in edges)
    return g

def optimize(k,g,cap):
    q=2*k+1; ds=[]; adj=dict((v,tuple(g[v])) for v in g)
    for s in range(6):
        def walk(v,path):
            for u in adj.get(v,()):
                if u==s and len(path)%2 and len(path)>=3 and path[1]<v:
                    ds.append((tuple(edge(a,b) for a,b in zip(path,path[1:]+(s,))),(q+2-len(path))//2))
                elif u>s and u not in path and len(path)<q: walk(u,path+(u,))
        walk(s,(s,))
    if not ds: return 0,()
    sup=defaultdict(int)
    for j,(d,h) in enumerate(ds):
        for e in d: sup[e]|=1<<j
    S=[]; C=[]; EE=[]
    for e,m in sorted(sup.items(),key=lambda x:(int(x[0][1]<6),-x[1].bit_count())):
        cost=1+int(e[1]<6)
        if any(c<=cost and m&n==m for n,c in zip(S,C)): continue
        S.append(m); C.append(cost); EE.append(e)
    rows=[]
    for j,(d,h) in enumerate(ds):
        opts=tuple(i for i,s in enumerate(S) if s>>j&1)
        rows.append((1<<j,opts,sum(1<<i for i in opts),min(C[i] for i in opts)))
    rows.sort(key=lambda r:(len(r[1]),-r[3]))
    D=[sum(1<<j for j,(_,h) in enumerate(ds) if h>=v) for v in (1,2,3)]
    @memo(None)
    def rec(a,b,c,B):
        if not a: return ()
        if B<=0: return None
        used=lb=0; picks=None
        for bit,opts,om,c0 in rows:
            if not a&bit: continue
            if picks is None: picks=opts
            if not used&om:
                used|=om; lb+=c0*(1+int(bool(b&bit))+int(bool(c&bit)))
                if lb>B: return None
        for j in sorted(picks,key=lambda j:-(S[j]&a).bit_count()/C[j]):
            if C[j]>B: continue
            m=S[j]; sub=rec((a&~m)|(b&m),(b&~m)|(c&m),c&~m,B-C[j])
            if sub is not None: return (j,)+sub
        return None
    for B in range(cap+1):
        sol=rec(*D,B)
        if sol is not None:
            v=Counter(EE[j] for j in sol); rec.cache_clear()
            assert all(sum(v[e] for e in d)>=h for d,h in ds) and max(v.values())<=k
            assert B==sum(r*(1+(e[1]<6)) for e,r in v.items())
            return B,tuple(sorted((*e,r) for e,r in v.items()))
    rec.cache_clear()
    return cap+1,None

def witness(k,graphs,tabs,conf,cap):
    g=nx.Graph(); ts=[]
    for i,(t,s) in enumerate(conf):
        H=graphs[t]; mp={v:6+40*i+v for v in H}
        mp.update(zip(s,(2*i,2*i+1,(2*i+2)%6,(2*i+3)%6)))
        g.add_edges_from((mp[u],mp[v]) for u,v in H.edges()); ts.append(tabs[t](s))
    if not nx.check_planarity(g)[0]: return None
    C,vec=optimize(k,g,cap)
    if vec is None: return None
    tot=[sum(ts[i][u] for i,u in enumerate(s)) if all(ts[i][u]>=0 for i,u in enumerate(s)) else -1 for s in tr]
    assert sum(k*(t+1)+1 for t,s in conf)-max(tot)==1
    R=g.copy(); w={v:1+(v<6) for v in R}; new=max(R)+1
    for a,b,r in vec:
        R.remove_edge(a,b); path=[a]+list(range(new,new+2*r))+[b]
        nx.add_path(R,path); w.update({z:min(w[a],w[b]) for z in path[1:-1]}); new+=2*r
    cover=nx.Graph()
    for a,b in R.edges():
        for j in (0,1): cover.add_edge((a,j),(b,1-j))
    og=min(nx.shortest_path_length(cover,(v,0),(v,1)) for v in R)
    assert og>=2*k+3 and sum(w.values())==sum(len(graphs[t]) for t,s in conf)+2*C
    return (conf,C,vec,og,sum(w.values()),max(tot)+C,tot)

def run(k):
    graphs,tabs,triples,reps=catalogue(k)
    shapes=sorted(set.union(*(set(d) for d in reps.values()))); ids={s:i for i,s in enumerate(shapes)}
    geom={h:[ids[s] for s in d] for h,d in reps.items()}
    perms2={(a,b,h):((a,1^a,2+b,3^b) if h==0 else (2+b,3^b,a,1^a)) for a,b,h in I.product(range(2),repeat=3)}
    act={(i,a,b,h):ids[reorder_graph(s,p)] for i,s in enumerate(shapes) for (a,b,h),p in perms2.items()}
    def orbit(g,table):
        o=set()
        for v in I.product(range(2),repeat=3):
            for h in range(2):
                r=tuple(table[g[i],v[i],v[(i+1)%3],h] for i in range(3))
                if h: r=r[::-1]
                for i in range(3): o.add(r[i:]+r[:i])
        return o
    pact={(m,a,b,h):reorder(m,p) for m in reps for (a,b,h),p in perms2.items()}
    pp=[]
    while triples:
        h=min(triples); o=orbit(h,pact); assert o<=triples
        triples.difference_update(o); pp.append(h)
    pp.sort(key=lambda h:len(geom[h[0]])*len(geom[h[1]])*len(geom[h[2]]))
    cap=6 if k==2 else 9
    print("k, distinct truncated graph types, profile orbits, raw products before symmetry:",
          k,len(shapes),len(pp),sum(np.prod([len(geom[p]) for p in h]) for h in pp),flush=True)
    tested=set(); seen=0; hist=Counter(); planarbest=cap+1; best=None; complete=True
    for runid,h in enumerate(pp):
        for x in I.product(*(geom[p] for p in h)):
            if x in tested: continue
            if time.monotonic()-start>276: complete=False; break
            o=orbit(x,act); assert not tested.intersection(o); tested.update(o); seen+=1
            g=make_ring([shapes[j] for j in x])
            C,_=optimize(k,g,cap); hist[C]+=len(o)
            if C<planarbest:
                conf=[reps[p][shapes[j]] for p,j in zip(h,x)]
                win=witness(k,graphs,tabs,conf,C) if C<=cap else None
                if win is not None:
                    assert win[1]==C; best=win; planarbest=C
                    print("new planar witness (terminals,C,repair,odd girth,W,M,trace table):",win,flush=True)
        if not complete: break
    print("k,complete,profile orbits visited,total graph orbits tested, exact truncated cost histogram",
          "(last bin means above cap), best planar cost, elapsed:",
          k,complete,runid+1,seen,sorted(hist.items()),planarbest,round(time.monotonic()-start,1),flush=True)

for k in (2,3):
    if time.monotonic()-start<250: run(k)
```
