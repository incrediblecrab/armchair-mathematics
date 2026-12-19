```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
import networkx as nx
import numpy as np

# Test a minimality prune. Call K hard if the robber confined to K can
# defeat two cops moving anywhere in G. For every w in N(K), hardness
# requires an induced w-x-y-z with x,y,z in K. Otherwise w is complete
# or anticomplete to each component of K-N[w] from every contact x in
# K adjacent to w: park w, then walk to a contact covering the component.
#
# Consequently w cannot distinguish adjacent vertices a,b anticomplete
# to K: b-a-w-x-y-z would be induced. Thus the components anticomplete
# to K are modules, and all their external neighborhoods are subsets
# of N(K), which the original guard 0 dominates.

def induced(G,p):
    return all(G.has_edge(p[i],p[j]) == (j==i+1)
               for i,j in combinations(range(len(p)),2))

def paths(G,k):
    def grow(p,left):
        if len(p)==k:
            if p[0]<p[-1]:
                yield p
            return
        nb=set(G[p[-1]])
        for v in nb & left:
            yield from grow(p+(v,),left-nb)
    for v in G:
        yield from grow((v,),set(G)-{v})

# Exact local certificate, including arbitrary chords on the cycle
# incident with w. Each core tail is anticomplete to the whole C6.
hist=Counter()
survivors=[]
for mask in range(1,64,2):
    H=nx.cycle_graph(6)
    H.add_edges_from((6,i) for i in range(6) if mask>>i&1)
    nx.add_path(H,[6,7,8,9])
    count=sum(1 for _ in paths(H,6))
    changes=sum(((mask>>i)^(mask>>((i+1)%6)))&1 for i in range(6))
    assert count>=changes
    hist[changes,count]+=1
    if not count:
        survivors.append(mask)
print("cycle-contact masks at w: (cycle transitions, P6 sets) -> number:",sorted(hist.items()))
print("P6-free masks with w adjacent to 0 and a three-edge tail into K:",survivors)
assert survivors==[63]

def game(G,d,region=None):
    V=sorted(G); n=len(V)
    R=set(V) if region is None else set(region)
    nb=[[j for j,y in enumerate(V) if x==y or y in G[x]] for x in V]
    N=np.array([sum(1<<j for j in L) for L in nb],dtype=np.uint32)
    T=np.full((n,)*d,sum(1<<j for j,v in enumerate(V) if v in R),dtype=np.uint32)
    for i in range(d):
        sh=[1]*d; sh[i]=n
        T&=~N.reshape(sh)
    reps=tuple(np.array(i) for i in zip(*combinations_with_replacement(range(n),d)))
    history=[]
    while True:
        t=T[reps]
        history.append((sum(int(s).bit_count() for s in t),int(np.count_nonzero(t))))
        E=np.zeros_like(T)
        for j in range(n):
            if V[j] in R:
                E|=((T>>j)&1)*N[j]
        for i in range(d):
            slab=np.moveaxis(E,i,0)
            E=np.moveaxis(np.stack([np.bitwise_and.reduce(slab[l],axis=0) for l in nb]),0,i)
        E&=T
        if np.array_equal(T,E):
            return history
        T=E

pairs=list(combinations(range(6),2))
P=nx.Graph()
P.add_nodes_from(range(15))
P.add_edges_from((i,j) for i,j in combinations(P,2) if set(pairs[i]).isdisjoint(pairs[j]))
S={i for i,q in enumerate(pairs) if 0 in q}

# Three different components anticomplete to K, with two distinct
# boundary vertices. The second boundary vertex has a different star;
# the two boundary vertices are adjacent, so one does not manufacture
# the previously identified different-star P6. All outside components
# that see a boundary vertex are complete to that vertex.
G=nx.relabel_nodes(P,{i:i+8 for i in P})
nx.add_cycle(G,range(6))
G.add_edge(6,7)
G.add_edges_from((w,i) for w in (6,7) for i in range(6))
G.add_edges_from((6,i+8) for i in S)
G.add_edges_from((7,i+8) for i,q in enumerate(pairs) if 1 in q)
nx.add_cycle(G,range(23,27))
nx.add_path(G,range(27,30))
G.add_edges_from((6,i) for i in range(23,27))
G.add_edges_from((7,i) for i in range(27,30))

def audit(G,K):
    W=set.union(*(set(G[v]) for v in K))-K
    I=set(G)-K-W
    assert 0 in I and W<=set(G[0])
    assert K in list(nx.connected_components(G.subgraph(set(G)-{0}-set(G[0]))))
    parts=list(nx.connected_components(G.subgraph(I)))
    print("order,size,P6 sets:",len(G),len(G.edges),sum(1 for _ in paths(G,6)))
    print("external components and their contact sets:",
          [(sorted(C),sorted(set.union(*(set(G[u]) for u in C))-C)) for C in parts])
    for C in parts:
        for w in W:
            assert not (C&set(G[w])) or C<=set(G[w])
    for w in sorted(W):
        T=G.subgraph(K|{w})
        tails=sum(w in (p[0],p[-1]) for p in paths(T,4))
        print("w, induced three-edge tails into K:",w,tails)
    # Compress all of I, even components not containing 0, to 0.
    # This map preserves every move (including passes). When capture
    # in the compressed game occurs at 0, the cop on 0 seals all exits.
    # A second cop walks to a contact complete to the robber's component.
    H=G.subgraph(K|W|{0}).copy()
    f={v:0 if v in I else v for v in G}
    assert all(f[u]==f[v] or H.has_edge(f[u],f[v]) for u,v in G.edges)
    for C in parts:
        assert any(C<=set(G[w]) for w in W)
    print("compressed order,size,P6 sets:",len(H),len(H.edges),sum(1 for _ in paths(H,6)))
    for name,B in [("original",G),("compressed",H)]:
        print(name,"2 mobile, confined to K:",game(B,2,K))
        print(name,"unrestricted 2:",game(B,2),"unrestricted 3:",game(B,3))

# First audit the exact separate completion already certified hard.
J=nx.relabel_nodes(P,{i:i+7 for i in P})
nx.add_cycle(J,range(6))
J.add_edges_from((6,i) for i in range(6))
J.add_edges_from((6,i+7) for i in S)
audit(J,set(range(7,22)))
# Test whether the larger proposed example really is P6-free and hard;
# no affirmative assumption about it is used in the audit.
audit(G,set(range(8,23)))
```
