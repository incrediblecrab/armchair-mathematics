```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def adj(G):
    v = list(G)
    ix = {a:i for i,a in enumerate(v)}
    return [sum(1<<ix[b] for b in G[a]) for a in v]

def pcount(g,k):
    def dfs(v,av,left):
        nxt = g[v] & av
        if left == 1:
            return nxt.bit_count()
        return sum(dfs(w,av & ~g[v],left-1) for w in bits(nxt))
    return sum(dfs(v,((1<<len(g))-1) ^ (1<<v),k-1) for v in range(len(g)))//2

# Forget the guard traces except that every turn they can target any one
# vertex of Q. A cop at z moves within Q. At z' surviving two distinct
# replies is necessary and sufficient against a single forbidden vertex.
def pointgame(g):
    n=len(g)
    full=(1<<n)-1
    N=[t | 1<<v for v,t in enumerate(g)]
    W=[full ^ t for t in N]
    while True:
        good=[]
        for w in W:
            good.append(sum(1<<i for i,t in enumerate(N)
                            if (t & w).bit_count() >= 2))
        U=W.copy()
        for z in range(n):
            for y in bits(N[z]):
                U[z] &= good[y]
        if W==U:
            return W
        W=U

atlas=nx.graph_atlas_g()
counts=Counter()
seeds=[]
for G in atlas:
    n=len(G)
    if n==0 or not nx.is_connected(G):
        continue
    g=adj(G)
    if pcount(g,6):
        continue
    counts[n,"P6free"]+=1
    if any(pointgame(g)):
        counts[n,"point_survivor"]+=1
        seeds.append((n,g))
print("atlas connected component census",sorted(counts.items()),flush=True)
print("atlas survivors",seeds[:6],flush=True)

# Every connected 8-vertex graph has a noncut vertex. For P6-free G the
# remaining connected 7-vertex graph is still P6-free. Counts here are
# rooted extensions, not isomorphism classes.
tested=survived=0
examples=[]
for G in atlas:
    if len(G)!=7 or not nx.is_connected(G):
        continue
    core=adj(G)
    if pcount(core,6):
        continue
    for t in range(1,128):
        g=[m | (((t>>i)&1)<<7) for i,m in enumerate(core)]+[t]
        W=pointgame(g)
        tested+=1
        if any(W) and pcount(g,6)==0:
            survived+=1
            if len(examples)<5:
                examples.append((g,W))
print("8-vertex extensions examined; P6-free point survivors",
      tested,survived,examples,flush=True)

def pairbank(m,drop):
    omit={(i,i+1) for i in range(0,m-1,2)} if drop else set()
    P=[p for p in combinations(range(m),2) if p not in omit]
    return [sum(1<<j for j,y in enumerate(P) if not set(x).intersection(y)) for x in P]

def trace_options(g):
    # All traces T compatible with P6-freeness of Q+d: removing d from
    # a path gives a P5, P1+P4, or P2+P3 with one marked end per piece.
    n=len(g)
    full=(1<<n)-1
    N=[v | 1<<i for i,v in enumerate(g)]
    paths=[[] for _ in range(6)]
    def dfs(v,root,used,blocked,av,k):
        paths[k].append((used,blocked,root))
        if k<5:
            for w in bits(av & g[v]):
                dfs(w,root,used | 1<<w,blocked | N[w],av & ~N[v],k+1)
    for v in range(n):
        dfs(v,1<<v,1<<v,N[v],full ^ (1<<v),1)
    bad={(u,r) for u,_,r in paths[5]}
    for k in (1,2):
        bad.update((u|v,r|s) for u,b,r in paths[k] for v,_,s in paths[5-k] if not b&v)
    masks=np.arange(full+1,dtype=np.int32)
    keep=np.ones(len(masks),dtype=bool)
    for u,r in bad:
        keep &= (masks & u)!=r
    return masks[keep]

def point_or_trace(g,T):
    # Vectorized, one independent game per trace T. The pair may forbid
    # a singleton OR the whole trace T, not both in the same challenge.
    n=len(g)
    full=(1<<n)-1
    N=[v | 1<<i for i,v in enumerate(g)]
    W=np.tile(np.array([full^t for t in N],dtype=np.int32),(len(T),1))
    while True:
        good=np.zeros_like(W)
        for i,t in enumerate(N):
            replies=W & t
            good |= (((replies & (replies-1))!=0) &
                     ((replies & ~T[:,None])!=0)).astype(np.int32)<<i
        U=W.copy()
        for z in range(n):
            U[:,z] &= np.bitwise_and.reduce(good[:,list(bits(N[z]))],axis=1)
        if np.array_equal(U,W):
            return np.any(W!=0,axis=1)
        W=U

for name,g in [("3x3 rook",adj(nx.line_graph(nx.complete_bipartite_graph(3,3)))),
               ("Petersen",pairbank(5,False)),("6 minus matching",pairbank(6,True)),
               ("6 full",pairbank(6,False))]:
    assert not pcount(g,6)
    T=trace_options(g)
    ok=T[point_or_trace(g,T)]
    print(name,"Q size",len(g),"point fixed states",sum(m.bit_count() for m in pointgame(g)),
          "P6-free single traces",len(T),
          "also surviving point-or-trace game",len(ok),
          "by weight",sorted(Counter(int(t).bit_count() for t in ok).items()),
          flush=True)
```
