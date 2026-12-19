```python
from itertools import product, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

@lru_cache(None)
def comp(n,k):
    if k==1:
        return [(n,)]
    return [(v,)+w for v in range(n+1) for w in comp(n-v,k-1)]

def profiles():
    for s in range(5):
        for z in range((1+s)//2+1):
            for b in comp(1+s-2*z,5):
                for d in comp(s,5):
                    p=tuple(zip(b,d))
                    if any(tuple(p[(j+h*i)%5] for i in range(5))<p
                           for j in range(5) for h in (1,-1)): continue
                    u=[13-bi-di for bi,di in p]
                    v=[u[i]+u[(i-1)%5]+u[(i+1)%5]-u[(i-2)%5]-u[(i+2)%5] for i in range(5)]
                    if min(v)<2 or any(x%2 for x in v): continue
                    a=tuple(x//2 for x in v)
                    if sum(x*y for x,y in zip(a,d))<=9:
                        yield s,z,b,d,a

@lru_cache(None)
def xgraphs(h):
    t=len(h)
    pairs=[(i,j) for i in range(t) for j in range(i) if h[i]<0 or h[i]!=h[j]]
    perms=[p for p in permutations(range(t)) if all(h[i]==h[p[i]] for i in range(t))]
    seen=set()
    out=[]
    for m in range(1<<len(pairs)):
        if m in seen: continue
        g=[0]*t
        for k,(i,j) in enumerate(pairs):
            if m>>k&1:
                g[i]|=1<<j
                g[j]|=1<<i
        if any((g[i]>>j&1) and (g[i]&g[j]) for i,j in pairs): continue
        for p in perms:
            seen.add(sum(((g[p[i]]>>p[j])&1)<<k for k,(i,j) in enumerate(pairs)))
        out.append(tuple(g))
    return out

def rowcases():
    for s,z,b,d,a in profiles():
        if any(a[i]+a[(i+2)%5]>13 for i in range(5)): continue
        h=tuple(i for i in range(5) for _ in range(b[i]))+(-1,)*z
        t=len(h)
        anch=tuple(sum(1<<x for x in range(t) if h[x]==i) for i in range(5))
        q=9-sum(x*y for x,y in zip(a,d))
        for g in xgraphs(h):
            masks=[[m for m in range(1<<t)
                    if not (m & (anch[(i-1)%5]|anch[(i+1)%5]))
                    and all(not(m>>x&1 and m&g[x]) for x in range(t))]
                   for i in range(5)]
            rows=[]
            for x in range(t):
                cap=[max((m.bit_count() for m in masks[i] if m>>x&1),default=0)
                     for i in range(5)]
                ranges=[range(int(h[x]==i),a[i]+int(h[x]==i)) if cap[i] else (0,)
                        for i in range(5)]
                R=[]
                for n in product(*ranges):
                    delta=13-g[x].bit_count()-sum(n)
                    if not 0<=delta<=q: continue
                    if any(h[x]!=i and not ((g[x]&anch[i]) or n[(i-1)%5] or n[(i+1)%5])
                           for i in range(5)): continue
                    if any(a[i]+a[(i+2)%5]-n[i]-n[(i+2)%5]>=13 for i in range(5)): continue
                    loss=sum(n[i]*max(0,b[i]+n[(i-1)%5]+n[(i+1)%5]-cap[i])
                             for i in range(5))
                    if loss+delta<=q: R.append((delta,n))
                if not R: break
                rows.append(R)
            if len(rows)==t:
                yield s,b,d,a,anch,q,g,masks,rows

def tables(i,a,b,anch,masks,cols,budget):
    n=a[i]-1
    t=len(cols)
    target=tuple(col[i]-((anch[i]>>x)&1) for x,col in enumerate(cols))
    opt=[]
    for m in masks[i]:
        bits=tuple((m>>x)&1 for x in range(t))
        if not all(0<=v-y<=n-1 for v,y in zip(target,bits)): continue
        cost=max(0,b[i]-sum(bits)+sum(max((c[j] for c,y in zip(cols,bits) if y), default=0)
                                     for j in ((i-1)%5,(i+1)%5)))
        if cost<=budget: opt.append((m,bits,cost))
    def rec(k,n,tgt,B):
        if not n:
            if not any(tgt):
                yield ()
            return
        for j in range(k,len(opt)):
            m,bits,c=opt[j]
            if c>B or not all(0<=v-y<=n-1 for v,y in zip(tgt,bits)): continue
            for tail in rec(j,n-1,tuple(v-y for v,y in zip(tgt,bits)),B-c):
                yield (m,)+tail
    for tup in rec(0,n,target,budget):
        yield tuple(Counter((anch[i],)+tup).items())

def check(d,g,tabs):
    types=[(i,m,v) for i,tab in enumerate(tabs) for m,v in tab]
    T=len(types)
    w=[v for i,m,v in types]+[1]*len(g)
    adj=[0]*len(w)
    def edge(u,v):
        adj[u]|=1<<v
        adj[v]|=1<<u
    for u,(i,m,_) in enumerate(types):
        for v,(j,n,_) in enumerate(types[:u]):
            if (i-j)%5 in (1,4) and not (m&n): edge(u,v)
        for x in range(len(g)):
            if m>>x&1: edge(u,T+x)
    for x,gx in enumerate(g):
        for y in range(x):
            if gx>>y&1: edge(T+x,T+y)
    V=range(len(w))
    deg=[sum(w[j] for j in V if row>>j&1) for row in adj]
    if max(deg)>13 or any(deg[j]>13-d[i] for j,(i,m,_) in enumerate(types)): return
    e2=sum(v*h for v,h in zip(w,deg))
    if e2<420: return
    for u in V:
        if w[u]>1 and not adj[u]: return
        for v in range(u):
            if adj[u]>>v&1:
                assert not (adj[u]&adj[v])
            elif not (adj[u]&adj[v]): return
    rep=list(dict.fromkeys(adj))
    W=tuple(sum(w[j] for j in V if adj[j]==r) for r in rep)
    Q=nx.Graph()
    Q.add_nodes_from(range(len(W)))
    for i,r in enumerate(rep):
        for j in range(i):
            if r>>adj.index(rep[j])&1: Q.add_edge(i,j)
    alpha=max(sum(W[v] for v in K) for K in nx.find_cliques(nx.complement(Q)))
    if alpha<=13:
        assert sum(W)==33 and e2%2==0
        return Q,W,e2//2,alpha

families=[]
stats=Counter()
for s,b,d,a,anch,q,g,masks,rows in rowcases():
    for rr in product(*rows):
        B=q-sum(delta for delta,col in rr)
        if B<0: continue
        cols=[col for delta,col in rr]
        opts=[list(tables(i,a,b,anch,masks,cols,B)) for i in range(5)]
        if not all(opts): continue
        stats[s,"margin systems"]+=1
        for tabs in product(*opts):
            stats[s,"tables"]+=1
            r=check(d,g,tabs)
            if r is None: continue
            stats[s,"valid"]+=1
            Q,W,e,alpha=r
            for H,records in families:
                if len(H)!=len(Q): continue
                iso=nx.algorithms.isomorphism.GraphMatcher(H,Q)
                weights=min((tuple(W[p[i]] for i in H) for p in iso.isomorphisms_iter()),default=None)
                if weights is not None: break
            else:
                H=Q
                records={}
                families.append((H,records))
                iso=nx.algorithms.isomorphism.GraphMatcher(H,Q)
                weights=min(tuple(W[p[i]] for i in H) for p in iso.isomorphisms_iter())
            if weights not in records: stats[s,"new"]+=1
            records[weights]=(e,alpha)
print("enumeration:",sorted(stats.items()))
for f,(Q,records) in enumerate(families):
    print("family",f,"quotient edges",sorted(Q.edges()),"graphs",len(records))
    print("weights (A=10,B=11,...):",
          " ".join("".join("0123456789ABCDEF"[n] for n in W) for W in sorted(records)))
    print("by (red edges,alpha)",sorted(Counter(records.values()).items()))
```
