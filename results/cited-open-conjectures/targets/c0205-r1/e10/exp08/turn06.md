```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import networkx as nx

H = ((7,0),(7,1),(8,1),(8,2),(9,3),(10,3),(10,4),(11,5),(12,5),(13,6))
E0 = set(H)
F = (1 << 14) - 1
I = tuple(127 ^ (1 << i) for i in range(7))
M3 = tuple(sum(1 << i for i in t) for t in combinations(range(7),3))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

# Orient both interiors toward their heavy exits: reverse X, leave Y forward.
# The eighth row selects matching endpoints. Thus every column sums to three.
@lru_cache(None)
def possible(side, allowed, match=127):
    demand = tuple(4-sum((v if side==0 else u-7)==i for u,v in H) for i in range(7))+(3,)
    masks = allowed+(match,)
    if any(m.bit_count()<d for m,d in zip(masks,demand)):
        return None
    net = nx.DiGraph()
    for i,(m,d) in enumerate(zip(masks,demand)):
        net.add_edge(15,i,capacity=d)
        for j in bits(m):
            net.add_edge(i,8+j,capacity=1)
    for j in range(7):
        net.add_edge(8+j,16,capacity=3)
    val,fl = nx.maximum_flow(net,15,16)
    if val!=21:
        return None
    alt = nx.DiGraph()
    alt.add_nodes_from(range(15))
    for i,m in enumerate(masks):
        for j in bits(m):
            arc = (8+j,i) if fl[i][8+j] else (i,8+j)
            alt.add_edge(*arc)
    scc = {x:k for k,c in enumerate(nx.strongly_connected_components(alt)) for x in c}
    return tuple(sum(1<<j for j in bits(m) if fl[i][8+j] or scc[i]==scc[8+j])
                 for i,m in enumerate(masks))

def join_union(A,B):
    # The sides can be selected independently; any two selected matching
    # endpoints on opposite sides can be paired. This is the exact arc union.
    rows = [0]*14
    for u,v in H:
        rows[u] |= 1<<v
    for i in range(7):
        for j in bits(A[i]):
            rows[j] |= 1<<i
        rows[7+i] |= B[i]<<7
        if A[7]>>i&1:
            rows[i] |= B[7]<<7
    return rows

@lru_cache(None)
def tests(n):
    return [sum(1<<v for v in s) for k in (0,1,2) for s in combinations(range(n),k)]

def flood(rows,b,live):
    seen=todo=b
    while todo:
        t=todo&-todo
        todo^=t
        z=rows[t.bit_length()-1]&live&~seen
        todo|=z
        seen|=z
    return seen

def cut(rows):
    n=len(rows)
    rev=[0]*n
    for u,r in enumerate(rows):
        for v in bits(r):
            rev[v]|=1<<u
    for s in tests(n):
        live=((1<<n)-1)^s
        for g,back in ((rows,False),(rev,True)):
            p=flood(g,live&-live,live)
            if p!=live:
                return (live^p if back else p),s
    return None

cuts=[]
for side in (0,1):
    for p in range(1,128):
        pure=p<<(7*side)
        for a,b in combinations(bits(F^pure),2):
            s=(1<<a)|(1<<b)
            other=F^pure^s
            l,r=(pure,other) if side else (other,pure)
            es=[e for e in H if (l>>e[0])&(r>>e[1])&1]
            if len(es)!=1:
                continue
            allowed=tuple(m & (p | ((s>>(7*side))&127)) if p>>i&1 else m
                          for i,m in enumerate(I))
            if possible(side,allowed) is not None:
                ab=(I,allowed) if side else (allowed,I)
                cuts.append((es[0],l,s,ab))
print("feasible cuts (heavy arc, L bitmask, S bitmask):",
      [(e,l,s) for e,l,s,_ in cuts])

stat=Counter()
seps=Counter()
refine=[]
for (e,l,s,ab),(f,ll,ss,cd) in combinations(cuts,2):
    if e==f:
        continue
    stat["distinct-heavy pairs"]+=1
    allowed=tuple(tuple(a&b for a,b in zip(i,j)) for i,j in zip(ab,cd))
    sides=[possible(i,t) for i,t in enumerate(allowed)]
    if None in sides:
        stat["infeasible margins"]+=1
        continue
    cert=cut(join_union(*sides))
    if cert is not None:
        stat["arc union already not strong"]+=1
        seps[cert]+=1
    else:
        refine.append((e,f,allowed))
print("unconditioned pair exclusions:",dict(stat))
print("common (L,S) mask certificates, number of pairs:",sorted(seps.items()))
if refine:
    sub=Counter()
    for e,f,allowed in refine:
        A,B=([t for m in M3 if (t:=possible(i,allowed[i],m)) is not None] for i in (0,1))
        for a in A:
            for b in B:
                sub["endpoint-conditioned unions"]+=1
                sub["still potentially strong"]+=cut(join_union(a,b)) is None
    print("refined",len(refine),"pairs:",dict(sub))

# Extract literal bypass certificates for all the removable heavy orbits of
# both previously extremal examples. Keep one short triple per example in print.
examples=[
 ((262,69,74,112,8232,1041,21,9219,8710,6280,4376,4768,2720,3392),
  {(0,8),(4,13),(7,0)}),
 ((74,137,266,37,42,14,3600,12545,13316,2136,2640,9376,549,4496),
  {(7,0),(8,2),(11,5)})]
for rows,t in examples:
    g=[sum(1<<(v+14*(a^((u,v) in t))) for v in bits(rows[u])) for a in (0,1) for u in range(14)]
    assert len(tests(28))==407 and cut(g) is None
    triples=[]
    critical=[]
    for u in range(14):
        for v in bits(rows[u]):
            if rows[u].bit_count()<=3 or sum(r>>v&1 for r in rows)<=3:
                continue
            w=v+14*((u,v) in t)
            h=g.copy()
            h[u]^=1<<w
            cert=cut(h)
            if cert is not None:
                L,S=cert
                assert L>>u&1 and not (L|S)>>w&1
                critical.append((u,w,tuple(bits(S))))
            else:
                G=nx.DiGraph((a,b) for a,r in enumerate(h) for b in bits(r))
                ps=list(nx.node_disjoint_paths(G,u,w,cutoff=3))
                assert len(ps)==3 and all(set(p[1:-1]).isdisjoint(q[1:-1]) for p,q in combinations(ps,2))
                assert all(h[a]>>b&1 for p in ps for a,b in zip(p,p[1:]))
                triples.append(ps)
    print("strong deletions / critical witnesses / removable-heavy triples / shortest certificate:",
          407,critical,len(triples),min(triples,key=lambda ps:sum(map(len,ps))))
```
