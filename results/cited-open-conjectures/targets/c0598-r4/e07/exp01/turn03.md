```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
import networkx as nx

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def openm(g):
    g = nx.convert_node_labels_to_integers(g)
    return tuple(sum(1 << j for j in g[i]) for i in range(len(g)))

def paths(G,k):
    full = (1 << len(G))-1
    def rec(p,allowed):
        if len(p)==k:
            if p[0]<p[-1]:
                yield p
            return
        x=p[-1]
        for y in bits(allowed & G[x]):
            yield from rec(p+(y,),allowed & ~G[x])
    for x in range(len(G)):
        yield from rec((x,),full ^ (1<<x))

def append(G,m):
    b = 1 << len(G)
    return tuple(s | (b if m>>i&1 else 0) for i,s in enumerate(G))+(m,)

def hasP6(G):
    full=(1<<len(G))-1
    def go(x,avail,d):
        z=G[x]&avail
        if d==1: return bool(z)
        nxt=avail&~G[x]
        return any(go(v,nxt,d-1) for v in bits(z))
    return any(go(x,full^(1<<x),5) for x in range(len(G)))

def relax(G,options):
    # For each target vertex q, each option is a possible anchor
    # neighborhood containing q. Allow the robber to choose that option
    # afresh even after seeing the mobile move and the requested target.
    # Mobile restricted to Q. Nonempty output is only an upper bound.
    N=[t|1<<i for i,t in enumerate(G)]
    full=(1<<len(G))-1
    S=[full^m for m in N]
    hist=[]
    @lru_cache(None)
    def kill(E):
        return any(all(E & ~mask == 0 for mask in opts) for opts in options)
    while True:
        hist.append(sum(m.bit_count() for m in S))
        ok=[sum(1<<r for r,nr in enumerate(N) if not kill(nr&sy)) for sy in S]
        T=[]
        for x,s in enumerate(S):
            for y in bits(N[x]):
                s &= ok[y]
            T.append(s)
        if T==S:
            return hist
        S=T

def star_options(G):
    # One side consists of a vertex h missing Q. On the other side,
    # an anchor with footprint M requires G[Q+s+h] to be P6-free.
    # The induced P6 h-s-p1-p2-p3-p4 is a cheap preliminary filter.
    n=len(G)
    full=(1<<n)-1
    patterns={(sum(1<<v for v in p),1<<j) for p in paths(G,4) for j in (p[0],p[-1])}
    legal=[]
    for m in range(1,full+1):
        if not any(m & t == e for t,e in patterns):
            if not hasP6(append(append(G,m),1<<n)):
                legal.append(m)
    options=[]
    for q in range(n):
        mins=[]
        for m in sorted((m for m in legal if m>>q&1),key=int.bit_count):
            if not any(b&m==b for b in mins):
                mins.append(m)
        options.append(tuple(mins))
    return legal,options

atlas=Counter()
hard=[]
for g in nx.graph_atlas_g():
    if len(g)<1 or not nx.is_connected(g): continue
    G=openm(g)
    if hasP6(G): continue
    n=len(G)
    h=relax(G,[(1<<v,) for v in range(n)])
    atlas[n,'P6-free']+=1
    if not h[-1]: continue
    atlas[n,'singleton survives']+=1
    legal,options=star_options(G)
    h2=relax(G,options)
    if h2[-1]:
        atlas[n,'adaptive star survives']+=1
        hard.append((G,options))
print('exterior atlas: (order, test) -> count',sorted(atlas.items()),flush=True)
print('first unresolved adaptive-star exteriors (open rows, local-minimum options)',
      hard[:3],flush=True)

extra=[('Petersen',nx.petersen_graph()),('3x3 rook',nx.line_graph(nx.complete_bipartite_graph(3,3))),
       ('icosahedron',nx.icosahedral_graph())]
for n in (4,5,6):
    extra.append((f'{n}-prism of cliques',
                  nx.cartesian_product(nx.complete_graph(n),nx.path_graph(2))))
for n in (3,4,5,6):
    g=nx.complete_bipartite_graph(n,n)
    g.remove_edges_from((i,i+n) for i in range(n))
    extra.append((f'crown {n}',g))
for label,g in extra:
    G=openm(g)
    if hasP6(G):
        print(label,'contains P6'); continue
    n=len(G)
    h=relax(G,[(1<<v,) for v in range(n)])
    print(label,'singleton',h,end='; ')
    if h[-1]:
        legal,opts=star_options(G)
        hh=relax(G,opts)
        print('legal anchor masks by size',dict(sorted(Counter(m.bit_count() for m in legal).items())),
              'adaptive star',hh,flush=True)
    else:
        print('already won',flush=True)
```
