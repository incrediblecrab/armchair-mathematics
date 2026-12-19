```python
import itertools as it
import time, warnings
from collections import Counter, defaultdict
from functools import lru_cache

import networkx as nx
import numpy as np

start = time.monotonic()

# Test whether the six-cut construction works on arbitrary small planar
# quotients, not just those arising from the icosahedron. Enumerate all sphere
# triangulations by reversing a contraction at a minimum-degree vertex.
# A vertex of degree <=5 has an incident contractible edge: the nonfacial
# chords of its cyclic neighborhood are noncrossing and leave an ear.
def invariant(H):
    deg = dict(H.degree())
    return tuple(sorted((deg[i],tuple(sorted(deg[j] for j in H[i]))) for i in H))

def grow(level):
    out = defaultdict(list)
    for G in level:
        n = len(G)
        ok,emb = nx.check_planarity(G)
        assert ok
        for a in range(n):
            ring = list(emb.neighbors_cw_order(a))
            for d in (3,4,5):
                if d-1>len(ring): continue
                for j in range(len(ring)):
                    b = (ring+ring)[j:j+d-1]
                    if d==3 and a!=min(a,*b): continue
                    if any(G.degree(x)+(x in (b[0],b[-1]))<d for x in G if x!=a): continue
                    if G.degree(a)-(d-3)+1<d: continue
                    H = G.copy()
                    H.remove_edges_from((a,x) for x in b[1:-1])
                    H.add_edges_from((n,x) for x in [a]+b)
                    bucket = out[invariant(H)]
                    if not any(nx.is_isomorphic(K,H) for K in bucket):
                        bucket.append(H)
    return [H for bucket in out.values() for H in bucket]

words = [i for i in range(64) if i.bit_count()%2==0]
adj = [[sum(1<<j for j,y in enumerate(words) if (x^y).bit_count()==d)
        for x in words] for d in (2,4)]
ALL=(1<<32)-1
parity=np.array([i.bit_count()%2 for i in range(1<<19)],dtype=np.uint8)

def check(H):
    n=len(H)
    tri=max((t for t in it.combinations(H,3)
             if all(H.has_edge(a,b) for a,b in it.combinations(t,2))),
            key=lambda t:sum(H.degree(a) for a in t))
    order=list(tri)
    while len(order)<n:
        order.append(max(set(H)-set(order),key=lambda a:(sum(H.has_edge(a,b) for b in order),H.degree(a),-a)))
    prev=[tuple(i for i in range(j) if H.has_edge(order[i],order[j])) for j in range(n)]
    free=[(i,j) for j in range(1,n) for i in prev[j][1:]]
    k=len(free)
    arcs=[[(i,0 if i==prev[j][0] else 1<<free.index((i,j))) for i in prev[j]] for j in range(n)]
    assert arcs[2]==[(0,0),(1,1)]
    # For even words w modulo complementation the dot product is symplectic
    # on F2^4. Write [w_v]=(a_v,b_v) with a,b in F2^2. The individual choice
    # of complement freely sets z_v=wt(w_v)/2 mod 2. Thus prescribed distance
    # signs become the linear equations z_i+z_j+a_i*b_j+a_j*b_i = sign_ij.
    # Fix a proper four-coloring a. A row dependence is exactly an even
    # subgraph in EACH bicolored subgraph (the three possible neighbor colors
    # give linearly independent columns (1,a_i)). Test its cycle basis.
    colors=[0,1,2]+[0]*(n-3)
    spaces=set()
    def four(j):
        if j==n:
            basis=[]
            for a,b in it.combinations(range(4),2):
                parent=list(range(n)); path=[0]*n
                def find(v):
                    z=0
                    while parent[v]!=v:
                        z^=path[v]; v=parent[v]
                    return v,z
                for v in range(1,n):
                    for u,bit in arcs[v]:
                        if {colors[u],colors[v]}!={a,b}: continue
                        x,p=find(u); y,q=find(v)
                        d=p^q^bit
                        if x==y:
                            assert d
                            basis.append(d)
                        else:
                            parent[x]=y; path[x]=d
            spaces.add(tuple(sorted(basis)))
            return
        forbidden={colors[i] for i in prev[j]}
        for v in range(4):
            if v not in forbidden:
                colors[j]=v; four(j+1)
    four(3)
    if () in spaces: return 1<<k,0,0,None
    rem=np.arange(1<<k,dtype=np.int32)
    for basis in sorted(spaces,key=lambda b:(len(b),b)):
        reject=np.zeros(len(rem),dtype=bool)
        for c in basis: reject |= parity[rem&c]!=0
        rem=rem[reject]
        if not len(rem): break
    labels=[0,words.index(3)]+[0]*(n-2)
    tri0,tri1=words.index(5),words.index(12)
    def extend(j,mask):
        if j==n: return True
        options=ALL
        for i,b in arcs[j]: options &= adj[bool(mask&b)][labels[i]]
        while options:
            bit=options&-options; options-=bit
            labels[j]=bit.bit_length()-1
            if extend(j+1,mask): return True
        return False
    fail=0; first=None
    for z in rem:
        mask=int(z)
        labels[2]=tri1 if mask&1 else tri0
        if extend(3,mask):
            assert all((words[labels[i]]^words[labels[j]]).bit_count()==2+2*bool(mask&b)
                       for j in range(n) for i,b in arcs[j])
        else:
            fail+=1
            if first is None: first=(order,free,mask,sorted(H.edges()))
    return (1<<k)-len(rem),len(rem)-fail,fail,first

level=[nx.complete_graph(4)]
known={4:1,5:1,6:2,7:5,8:14,9:50,10:233,11:1249,12:7595}
for n in range(4,13):
    if n>4: level=grow(level)
    assert len(level)==known[n],(n,len(level))
    stats=Counter(); first=None
    for H in level:
        if sum(nx.triangles(H).values())//3>2*n-4:
            stats["glue on triangle"]+=1
            continue
        a,b,c,f=check(H)
        stats["irreducible triangulations"]+=1
        stats["linear six-cut certificates"]+=a
        stats["additional six-word certificates"]+=b
        stats["failed signatures"]+=c
        if f is not None and first is None: first=f
    print(n,len(level),dict(stats),"first failure",first,"seconds",round(time.monotonic()-start,2),flush=True)
    # Triangle gluing is exact: distances determine the coordinate-pattern
    # counts of three words up to common XOR and coordinate permutation.
    if first is not None or time.monotonic()-start>85 or n==11: break
```
