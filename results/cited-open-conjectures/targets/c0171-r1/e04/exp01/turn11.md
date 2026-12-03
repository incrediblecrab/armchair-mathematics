```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import isqrt
import networkx as nx
import sympy as sp

# Encode ALL radius witnesses simultaneously. H joins vertices whose
# distance in G is >=r. Its leaves are exactly the centers having a
# unique farthest vertex. Group each support with ALL of its H-leaves;
# take an isolated H-edge just once, and leave other vertices singleton.
# Removing any one group preserves a distance >=r for every survivor:
# a removed leaf sees only its support in H; an outside vertex losing
# only the support would itself have been one of the grouped leaves.
def groups(G):
    D = dict(nx.all_pairs_shortest_path_length(G))
    r = min(max(d.values()) for d in D.values())
    H = {u:{v for v,d in D[u].items() if d>=r} for u in G}
    out = []
    used = set()
    for u in G:
        leaves = {v for v in H[u] if len(H[v])==1}
        if leaves and u not in used:
            S = {u}|leaves
            assert not (S & used)
            used |= S
            out.append(S)
    out.extend({u} for u in G if u not in used)
    assert all(H[v]-S for S in out for v in G if v not in S)
    return r,out

def types(G):
    return Counter(tuple(sorted((G.degree[u],G.degree[v]))) for u,v in G.edges())

def exact(C):
    return sum(c/sp.sqrt(a*b) for (a,b),c in C.items())

P = 1<<100
@lru_cache(None)
def unit(q):
    return isqrt(P*P//q)

def sign(C,integer=0):
    z = P*integer+sum(c*unit(a*b) for (a,b),c in C.items())
    lo = z+sum(min(c,0) for c in C.values())
    hi = z+sum(max(c,0) for c in C.values())
    if lo>0 or hi<0:
        return 1 if lo>0 else -1
    return int(sp.sign(sp.simplify(exact(C)+integer)))

# General sufficient condition for averaging these star-group deletions:
# groups are independent in G and no vertex sees >2 neighbors in one
# group. For edge uv the groups of u,v remove the edge. For each other
# group, let k be the number of deleted neighbors of u. Its squared
# endpoint rescaling increases by k/(d-k). Sum of k is <=d-1.
# At d>=3 the sum of increases is <=(d-1)/(d-2)<=2; at d=2
# a surviving edge allows k<=1 so the sum is <=1. AM-GM across the
# endpoints gives sum_S R(G-S) <= (#groups)*R(G). Unlike the paired
# case this applies to repeated, non-mutual witnesses. Connectedness
# and exceptional even paths are separate checks.
def cap(G,part):
    return (all(not (set(G[v]) & S) for S in part for v in S) and
            all(len(set(G[v]) & S)<=2 for S in part for v in G))

def audit(G,r,part):
    C=types(G)
    gap=Counter({k:len(part)*v for k,v in C.items()})
    connected=exceptions=0
    for S in part:
        J=G.subgraph(set(G)-S)
        gap.subtract(types(J))
        if nx.is_connected(J):
            connected+=1
            assert nx.radius(J)>=r
            exceptions+=int(len(J)%2==0 and nx.is_tree(J) and
                            max(dict(J.degree()).values())==2)
    assert sign(gap)>=0
    return connected,exceptions,gap

edges=[(0,5),(0,7),(0,9),(1,3),(1,4),(1,6),(1,8),(2,4),(2,7),
       (2,8),(3,5),(3,6),(3,9),(4,7),(4,9),(5,6),(5,8),(6,8),(7,9)]
B=nx.Graph(edges)
stats=Counter()
example=None
# Split a vertex into two nonadjacent copies. For each original
# neighbor permit either incidence alone or both. This search does
# NOT require copies to be twins or farthest pairing to be an isometry.
for x in sorted(B):
    ns=sorted(B[x])
    for pattern in product((1,2,3),repeat=len(ns)):
        if sum(bool(t&1) for t in pattern)<2 or sum(bool(t&2) for t in pattern)<2:
            continue
        G=B.copy()
        for v,t in zip(ns,pattern):
            if not t&1:
                G.remove_edge(x,v)
            if t&2:
                G.add_edge(10,v)
        if not nx.is_biconnected(G):
            continue
        r,part=groups(G)
        stats["2-connected splittings"]+=1
        if r<3 or not cap(G,part):
            continue
        con,ep,gap=audit(G,r,part)
        stats["cap-certified averaging"]+=1
        if con!=len(part) or ep:
            continue
        stats["all group deletions connected nonexceptional"]+=1
        for S in part:
            # Identify two genuinely distinct-neighborhood H-leaves,
            # certified as unique-farthest sources of the same target.
            if len(S)<3:
                continue
            rows={v:nx.single_source_shortest_path_length(G,v) for v in S}
            leaves=[u for u,row in rows.items() if sum(t>=r for t in row.values())==1]
            if any(set(G[u])!=set(G[v]) for u in leaves for v in leaves):
                stats["with nontwin witnesses in a common group"]+=1
                if example is None:
                    example=(x,pattern,part,types(G),r,gap)
                break
print("Irregular nonautomorphic-base splittings:",dict(stats))
if example is not None:
    x,pattern,part,C,r,gap=example
    print("Nontwin example: split base vertex",x,"neighbor masks",pattern,
          "groups",part,"eccentricity radius",r,"edge types",sorted(C.items()),
          "R-r",sp.expand(exact(C)-r),"averaging slack",sp.expand(exact(gap)))

# Large degree ratios, with NO mutual pairs at all. In the cyclic
# interval graph double exactly one end of EVERY antipodal pair.
# Choose ends asymmetrically. H then consists entirely of 3-vertex
# stars. Old degrees need not be bounded, and the centers in each
# doubled bag do not have different farthest targets.
def cyclic_base(k):
    full=(1<<k)-1
    nodes={0,full}
    for i in range(k):
        x=0
        for j in range(k-1):
            x|=1<<((i+j)%k)
            nodes.add(x)
    G=nx.Graph()
    for x in nodes:
        for i in range(k):
            y=x^(1<<i)
            if y>x and y in nodes:
                G.add_edge(x,y)
    return G

def bagtypes(B,a,skip=()):
    d={i:sum(a[j] for j in B[i] if j not in skip) for i in B if i not in skip}
    C=Counter()
    for i,j in B.edges():
        if i not in skip and j not in skip:
            C[tuple(sorted((d[i],d[j])))]+=a[i]*a[j]
    return C

for k in (6,12,20,27):
    B=cyclic_base(k)
    full=(1<<k)-1
    pairs=[(i,full^i) for i in sorted(B) if i<(full^i)]
    a={}
    for t,(i,j) in enumerate(pairs):
        a[i],a[j]=(1,2) if (t*t+5*t+1)%11<5 else (2,1)
    for i,row in nx.all_pairs_shortest_path_length(B):
        assert max(row.values())==k and {j for j,z in row.items() if z==k}=={full^i}
    # Distances between distinct bags equal base distances; within
    # a doubled bag they are 2. Thus ALL expanded eccentricities are k.
    C=bagtypes(B,a)
    h=len(pairs)
    avg=Counter({p:h*c for p,c in C.items()})
    signs=Counter()
    for i,j in pairs:
        J=B.subgraph(set(B)-{i,j})
        assert nx.is_connected(J)
        # J contains a doubled bag of base degree >=2, hence the
        # corresponding expanded deletion is not a path (it has a C4).
        assert any(a[u]==2 and J.degree[u]>=2 for u in J)
        sub=bagtypes(B,a,{i,j})
        avg.subtract(sub)
        dif=C.copy()
        dif.subtract(sub)
        signs[sign(dif)]+=1
    assert sign(avg)>0 and sign(C,-k)>0
    ds=[sum(a[j] for j in B[i]) for i in B]
    print("k",k,"order",sum(a.values()),"delta,Delta",(min(ds),max(ds)),
          "eccentricities",{k:sum(a.values())},"witness stars",h,
          "group deletion signs",dict(signs),
          "R-r",sp.expand(exact(C)-k),flush=True)
```
