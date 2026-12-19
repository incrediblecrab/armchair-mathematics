```python
import itertools as I
from collections import Counter
from functools import lru_cache
import math
import networkx as nx
import numpy as np

def edge(x,y):
    return tuple(sorted((x,y)))

def disk(w,core,runs):
    B=sum(runs)
    G=nx.cycle_graph(B)
    G.add_edges_from((B+x,B+y) for x,y in core)
    pos=0
    for v,z in zip(w,runs):
        G.add_edges_from((B+v,i%B) for i in range(pos,pos+z+1))
        pos+=z
    return G,B

w=(0,1,2,0,3,4)
core=((0,1),(0,2),(0,3),(0,4),(1,2),(3,4))
runs=(4,3,4,4,4,3)
G,B=disk(w,core,runs)

# Reduce the 4096 boundary cases to four labelled graphs.
parts=dict(zip("ABCDEFGHIJ",[
    (0,2,4),(1,3),(5,7),(6,23),(8,10,24),
    (9,11,13,15),(12,14,22),(16,18,25),(17,19,21),(20,26)
]))
lab={x:a for a,S in parts.items() for x in S}
assert set(lab)==set(G) and sum(map(len,parts.values()))==len(G)
F={edge(x,y) for v in range(B) if G.degree(v)==3 for x,y in I.combinations(G[v],2)}
H=nx.empty_graph(len(G))
H.add_edges_from(F)
assert all(nx.is_connected(H.subgraph(P)) for P in parts.values())
def quotient(E):
    return {''.join(edge(lab[x],lab[y])) for x,y in E if lab[x]!=lab[y]}
base=set("AD AG AJ BG CD CF DE EF EG FH FI GH HJ IJ".split())
either=[{"BJ","GI"},{"BD","CG"}]
junctions=[v for v in range(B) if G.degree(v)==4]
rows=[[quotient(I.combinations(t,2)) for t in I.combinations(G[v],3)] for v in junctions]
for r in I.product(*rows):
    Q=quotient(F).union(*r)
    assert base<=Q and all(Q&s for s in either)
print("Branch sets",parts,"14 common quotient edges",sorted(base),"disjunctions",either,flush=True)
for extras in I.product(*map(sorted,either)):
    H=nx.Graph()
    H.add_edges_from(base|set(extras))
    ok,K=nx.check_planarity(H,counterexample=True)
    assert not ok
    K.remove_nodes_from(list(nx.isolates(K)))
    branch=sorted(v for v in K if K.degree(v)==3)
    assert len(branch)==6 and all(K.degree(v) in (2,3) for v in K)
    paths=[]
    for a in branch:
        for b in K[a]:
            P=[a,b]
            while P[-1] not in branch:
                P.append(next(x for x in K[P[-1]] if x!=P[-2]))
            if P[0]<P[-1]:
                paths.append(''.join(P))
    S=nx.Graph((p[0],p[-1]) for p in paths)
    assert nx.is_isomorphic(S,nx.complete_bipartite_graph(3,3))
    L,R=nx.bipartite.sets(S)
    print("extra",extras,"K3,3 sides",sorted(L),sorted(R),"nine paths",sorted(paths),flush=True)

# Exact unrestricted number of zero-deficit maps. For fixed hub colors, apply
# subset inversion to hub demands; the remaining rim constraints form step-two
# cycles. Count each cycle by the trace of its four-state transfer product.
def count(G,B):
    hubs=sorted(set(G)-set(range(B)))
    q=len(hubs)
    hi={v:i for i,v in enumerate(hubs)}
    spoke=[[hi[h] for h in G[v] if h in hi] for v in range(B)]
    coreN=[[hi[x] for x in G[h] if x in hi] for h in hubs]
    @lru_cache(None)
    def matrix(center,allowed):
        return np.array([[int(bool(allowed>>a&1) and
                              (center | (1<<a) | (1<<b)).bit_count()>=3)
                          for b in range(4)] for a in range(4)],dtype=np.int64)
    cycles=[]
    for k in range(math.gcd(2,B)):
        C=[k]
        while (C[-1]+2)%B!=k:
            C.append((C[-1]+2)%B)
        cycles.append(C)
    def bitset(seq):
        s=0
        for i in seq:
            s|=1<<i
        return s
    def intersection(seq):
        a=15
        for m in seq:
            a&=m
        return a
    weight={0:-3,1:2,2:-1,3:0,4:1}
    for actual in range(16):
        assert sum(weight[t.bit_count()] for t in range(16) if actual&t==actual)==int(actual.bit_count()>=3)
    total=0
    rimonly=0
    by_hub_colors=Counter()
    for c in I.product(range(4),repeat=q):
        if tuple(dict.fromkeys(c))!=tuple(range(len(set(c)))):
            continue
        mult=math.perm(4,len(set(c)))
        neighbor=[bitset(c[i] for i in row) for row in coreN]
        s=[bitset(c[i] for i in row) for row in spoke]
        terms=[[(m,weight[m.bit_count()]) for m in range(16)
                if weight[m.bit_count()] and m&N==N] for N in neighbor]
        cache={}
        def rim(allowed):
            prod=1
            for cyc in cycles:
                key=tuple((s[(v+1)%B],allowed[v]) for v in cyc)
                if key not in cache:
                    A=matrix(*key[0])
                    for T in key[1:]:
                        A=A@matrix(*T)
                    cache[key]=int(A.trace())
                prod*=cache[key]
            return prod
        rimonly+=mult*rim([15]*B)
        subtotal=0
        for t in I.product(*terms):
            allowed=[intersection(t[i][0] for i in row) for row in spoke]
            if min(allowed)>0:
                subtotal+=math.prod(p[1] for p in t)*rim(allowed)
        assert subtotal>=0
        total+=mult*subtotal
        by_hub_colors[len(set(c))]+=mult*subtotal
    return total,rimonly,dict(sorted(by_hub_colors.items()))

for lens in [(2,3),(3,3)]:
    small,b=disk((0,1),((0,1),),lens)
    brute=[0,0]
    for c in I.product(range(4),repeat=len(small)):
        ok=[len({c[x] for x in small[v]})>=min(3,small.degree(v)) for v in range(len(small))]
        brute[0]+=all(ok)
        brute[1]+=all(ok[:b])
    a,r,_=count(small,b)
    assert [a,r]==brute
    print("transfer count cross-check (n,full,rim only)",len(small),a,r,flush=True)
a,r,group=count(G,B)
print("27-vertex disk: all maps",4**len(G),"zero-deficit maps",a,
      "rim-satisfying maps",r,"zero-deficit maps by number of hub colors",group,
      "zero-deficit maps modulo color permutations",a//24 if a%24==0 else None,flush=True)
```
