```python
from itertools import product, permutations, combinations
from functools import lru_cache
import time, random
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool

# Separate the two clearance allocations from the low-colour signs.
# For fixed unsigned clearances the entire Petersen quotient has just
# 2^6 cycle syndromes, so signs need not be fixed in a universal witness.
families=[
 ("IsLR?CDAW",0),("GFwaKK",0),("Gie_pK",0),("M@O??SQHQHOoi?s??",11),
 ("O?LS`?_OIAOD_S?_?_GOB",4),("M_CaZa?_?G`BCGGG_",0),
 ("M]@KP?GC?C_b?W?W_",3),("M]@KOo_?gH?G?B?D_",2),
 ("Mia?__`G_B?RB?B?_",2),("MBZ@KA??_OaB?W?W_",6),("I@OZCMgs?",0),("EFz_",0),
 ("IFGaIQEaO",0),("G@Umf?",0),("IsH@acKBG",0),("MFwaK?@?gH?@?D?P_",0),
 ("Ks??gscIAHHA",0),("O]ooOC@?OG?B?J?C?CGCB",5)]
def bits(m):
    while m:
        z=m&-m;m^=z;yield z.bit_length()-1
def profiles(code,v):
    g=nx.from_graph6_bytes(code.encode()); order=sorted(g[v]);g.remove_node(v)
    assert nx.is_connected(g) and not any(g.has_edge(i,j) for i,j in combinations(order,2))
    order+=sorted(set(g)-set(order)); n=len(order);full=(1<<n)-1
    dist=dict(nx.all_pairs_shortest_path_length(g))
    ball=[[sum(1<<j for j,y in enumerate(order) if dist[x][y]<=r) for x in order] for r in range(4)]
    adj=[m^(1<<i) for i,m in enumerate(ball[1])]
    def packs(av,r,u=0):
        yield u
        while av:
            b=av&-av;av^=b
            yield from packs(av&~ball[r][b.bit_length()-1],r,u|b)
    @lru_cache(None)
    def bp(rem):
        poss={0}
        while rem:
            level=rem&-rem; side=0; signs=[0,0]
            while level:
                rem^=level;signs[side]|=level;z=0
                for j in bits(level):z|=adj[j]
                if z&signs[side]:return ()
                side^=1;level=z&rem
            poss={m|(s&7) for m in poss for s in signs}
        return tuple(poss)
    def depths(high,r):
        return tuple(next((j for j in range(r) if high&ball[j][i]),r) for i in range(3))
    ds=[(m,depths(m,3)) for m in packs(full,3)]; result=set()
    for c in packs(full,2):
        cc=depths(c,2)
        for d,dd in ds:
            if c&d:continue
            for b in bp(full^c^d):
                result.add(tuple((2 if c>>i&1 else 3 if d>>i&1 else b>>i&1,cc[i],dd[i]) for i in range(3)))
    return result
def tables(code,v):
    tabs=[]
    for p in permutations(range(3)):
        tab=bytearray(1728)
        for row in tables.source:
            a=[row[i] for i in p]
            signmask=sum(1<<j for j in range(4)
                if any(all(k>=2 or k==((2*j>>i&1)^f) for i,(k,c,d) in enumerate(a)) for f in (0,1)))
            for x,y,z in product(*[[4*i+j for i in range(c+1) for j in range(d+1)] for _,c,d in a]):
                tab[144*x+12*y+z]|=signmask
        tabs.append(bytes(tab))
    return list(dict.fromkeys(tabs))
catalog=[]
for f in families:
    tables.source=profiles(*f);catalog.append(tables(*f))
edges=sorted(tuple(sorted(e)) for e in nx.petersen_graph().edges())
q=nx.Graph();q.add_edges_from(edges)
neighbors=[sorted(q[i]) for i in range(10)]
basis=nx.cycle_basis(q,root=0)
assert len(basis)==6
edgeword={e:0 for e in edges}
for k,cy in enumerate(basis):
    for x,y in zip(cy,cy[1:]+cy[:1]):
        edgeword[min(x,y),max(x,y)]|=1<<k
target=sum(1<<i for i,c in enumerate(basis) if len(c)%2)
words=[]
for v in range(10):
    words.append([])
    for j in range(4):
        z=0
        for k,u in enumerate(neighbors[v]):
            if 2*j>>k&1:z^=edgeword[min(u,v),max(u,v)]
        words[-1].append(z)
@lru_cache(maxsize=400000)
def extend(s,v,menu):
    return sum(1<<x for x in {x^words[v][j] for x in bits(s) for j in bits(menu)})
def minimal(xs):
    out=[]
    for m in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any((t&m)==t for t in out):out.append(m)
    return tuple(out)
def robust(menus):
    # All choices of one menu independently at each vertex. Keep only the
    # smallest possible reachable-syndrome sets for a partial layout.
    cur=(1,)
    for v,ch in enumerate(menus):
        cur=minimal(extend(s,v,m) for s in cur for m in ch)
    return all(s>>target&1 for s in cur),len(cur),min(s.bit_count() for s in cur)
def test(ids,limit,seconds):
    start=time.monotonic();pool=IDPool()
    ts=list(dict.fromkeys(x for i in ids for x in catalog[i]))
    menus=[minimal(t[j] for t in ts) for j in range(1728)]
    good=[0 not in ch for ch in menus]
    def var(v,u,c,h):
        return pool.id((min(v,u),max(v,u),c,h))
    def threshold(v,u,c,h):
        if not h:return []
        cap=(2,3)[c]
        return [var(v,u,c,h)] if v<u else [-var(v,u,c,cap+1-h)]
    with Solver(name='g4') as sat:
        for v,u in edges:
            for c,cap in enumerate((2,3)):
                for h in range(1,cap):
                    sat.add_clause([-var(v,u,c,h+1),var(v,u,c,h)])
        forb=[]
        for j in range(1728):
            if good[j]:continue
            x,y,z=j//144,j//12%12,j%12
            if any(not good[j-step*mult] for a,mult in zip((x,y,z),(144,12,1))
                   for step in (1,4) if (a%4 if step==1 else a//4)):continue
            forb.append((x,y,z))
        for v in range(10):
            for row in forb:
                sat.add_clause([-lit for u,a in zip(neighbors[v],row)
                                 for c,h in enumerate(divmod(a,4)) for lit in threshold(v,u,c,h)])
        seen=0; best=0; result=None;exhausted=False
        while seen<limit and time.monotonic()-start<seconds:
            if not sat.solve():exhausted=True;break
            model=set(sat.get_model())
            vals=[]
            for v,u in edges:
                vals.append(4*sum(var(v,u,0,h) in model for h in (1,2))+
                            sum(var(v,u,1,h) in model for h in (1,2,3)))
            by=dict(zip(edges,vals))
            jj=[]
            for v in range(10):
                a=[by[v,u] if v<u else 11-by[u,v] for u in neighbors[v]]
                jj.append(144*a[0]+12*a[1]+a[2])
            assert all(good[j] for j in jj)
            ok,n,mn=robust([menus[j] for j in jj]);best=max(best,mn);seen+=1
            if ok:
                result=(vals,n,mn);break
            sat.add_clause([-x for x in model])
        print("family IDs",ids,"tables",len(ts),"universal unsigned local triples",sum(good),
              "minimal forbidden",len(forb),"unsigned layouts tested",seen,"exhausted",exhausted,
              "best worst-case syndrome count",best,"universal certificate",result,flush=True)
print("edges",edges,"cycle basis",basis,"all-different-join target",target,flush=True)
for ids,limit,sec in [
    (tuple(range(18)),15000,48),(tuple(range(12)),15000,45),
    ((1,10,0,17,12,15,13),15000,42),((1,10,0),10000,34),
    ((1,17,12),12000,35),((1,),5000,20)]:
    test(ids,limit,sec)
```
