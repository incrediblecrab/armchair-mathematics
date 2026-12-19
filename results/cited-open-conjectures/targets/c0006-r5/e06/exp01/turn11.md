```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import networkx as nx

@lru_cache(None)
def parts(n,k):
    return [(n,)] if k==1 else [(i,)+p for i in range(n+1) for p in parts(n-i,k-1)]

E=[(0,1),(0,2),(0,6),(1,3),(1,4),(2,3),(2,7),(3,5),(4,5),(4,7),(5,6),(6,7)]
H=nx.Graph(E)
stats=Counter()
graphs={}
unresolved=[]

def single_exception(a,h,n):
    # With one exceptional vertex there are no unknown joint incidences.
    typ=[(i,int(j<n[i])) for i in range(5) for j in range(a[i])]
    V=range(33)
    G=nx.Graph()
    G.add_nodes_from(V)
    for u,(i,x) in enumerate(typ):
        if x: G.add_edge(32,u)
        for v,(j,y) in enumerate(typ[:u]):
            if (i-j)%5 in (1,4) and not (x and y):
                G.add_edge(u,v)
    if G.number_of_edges()<210 or max(dict(G.degree()).values())>13:
        return
    N=[frozenset(G[v]) for v in V]
    for i,j in combinations(V,2):
        if G.has_edge(i,j):
            assert N[i].isdisjoint(N[j])
        elif N[i].isdisjoint(N[j]):
            return
    rep=list(dict.fromkeys(N))
    W=[N.count(r) for r in rep]
    Q=nx.Graph()
    Q.add_nodes_from(range(len(rep)))
    Q.add_edges_from((i,j) for i,j in combinations(Q,2) if N.index(rep[i]) in rep[j])
    alpha=max(sum(W[i] for i in K) for K in nx.find_cliques(nx.complement(Q)))
    if alpha>13: return
    iso=nx.algorithms.isomorphism.GraphMatcher(H,Q)
    key=min(tuple(W[f[i]] for i in range(8)) for f in iso.isomorphisms_iter())
    graphs.setdefault(key,[]).append((n,G.number_of_edges(),alpha))

for s in range(5):
    for z in range((s+1)//2+1):
        for b,d in product(parts(s+1-2*z,5),parts(s,5)):
            bd=tuple(zip(b,d))
            if any(tuple(bd[(j+r*i)%5] for i in range(5))<bd for j in range(5) for r in (-1,1)):
                continue
            u=[13-bi-di for bi,di in bd]
            a2=[sum(u)-2*(u[(i-2)%5]+u[(i+2)%5]) for i in range(5)]
            if any(v<2 or v%2 for v in a2): continue
            a=[v//2 for v in a2]
            B=9-sum(v*k for v,k in zip(a,d))
            if B<0 or any(a[i]+a[(i+2)%5]>13 for i in range(5)): continue
            stats[s,"profiles after independent-pair bound"]+=1
            h=tuple(i for i in range(5) for _ in range(b[i]))+(-1,)*z
            X=range(len(h))
            pairs=[(x,y) for x,y in combinations(X,2) if h[x]!=h[y] or h[x]==-1]
            for gm in range(1<<len(pairs)):
                F=[e for k,e in enumerate(pairs) if gm>>k&1]
                adj=[{v for u,v in F if u==x}|{u for u,v in F if v==x} for x in X]
                if any(adj[x]&adj[y] for x,y in F): continue
                rows=[]
                for x in X:
                    cap=[]
                    for i in range(5):
                        elig=[y for y in X if h[y] not in ((i-1)%5,(i+1)%5)]
                        cap.append(max((len(c) for k in range(1,len(elig)+1) for c in combinations(elig,k)
                                        if x in c and all(not (u in c and v in c) for u,v in F)),default=0))
                    ranges=[range(int(h[x]==i),a[i]+int(h[x]==i)) if cap[i] else (0,) for i in range(5)]
                    R=[]
                    for n in product(*ranges):
                        dx=13-len(adj[x])-sum(n)
                        if not 0<=dx<=B: continue
                        if any(h[x]!=i and not n[(i-1)%5] and not n[(i+1)%5]
                               and all(h[y]!=i for y in adj[x]) for i in range(5)): continue
                        if any(1+a[i]+a[(i+2)%5]-n[i]-n[(i+2)%5]>13 for i in range(5)): continue
                        cost=[n[i]*max(0,b[i]-cap[i]+n[(i-1)%5]+n[(i+1)%5]) for i in range(5)]
                        if dx+sum(cost)<=B: R.append((n,dx,cost))
                    if not R: break
                    rows.append(R)
                if len(rows)!=len(h): continue
                for selected in product(*rows):
                    stats[s,"joint rows"]+=1
                    ns,ds,costs=zip(*selected)
                    # On the non-anchor vertices of every type, adjacent exceptions
                    # must have disjoint red neighbourhoods.
                    if any(ns[x][i]-(h[x]==i)+ns[y][i]-(h[y]==i)>a[i]-1
                           for x,y in F for i in range(5)): continue
                    stats[s,"after disjointness"]+=1
                    rect=[[n[i]*n[(i+1)%5] for i in range(5)] for n in ns]
                    lost=[max([r[i] for r in rect]+[rect[x][i]+rect[y][i] for x,y in F]) for i in range(5)]
                    extra=[max([0,a[i]*b[i]-sum(n[i] for n in ns)+lost[i-1]+lost[i]]
                               +[r[i] for r in costs]) for i in range(5)]
                    if sum(ds)+sum(extra)>B: continue
                    stats[s,"after deficit budget"]+=1
                    if s: unresolved.append((s,z,b,d,gm,ns))
                    else: single_exception(a,h,ns[0])

print("independent structural audit",sorted(stats.items()))
print("unresolved s>0:",len(unresolved),unresolved[:3])
print("canonical weighted quotients and their one-exception margins:")
for W,recs in sorted(graphs.items()):
    print("".join(map(str,W)),recs)
```
