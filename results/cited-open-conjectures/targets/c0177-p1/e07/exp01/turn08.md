```python
from itertools import permutations, product, combinations
from functools import lru_cache
import time, random
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

families=[("GFwaKK",0),("I@OZCMgs?",0),("IsLR?CDAW",0),
          ("O]ooOC@?OG?B?J?C?CGCB",5),("IFGaIQEaO",0),
          ("MFwaK?@?gH?@?D?P_",0),("G@Umf?",0)]
P=list(permutations(range(3)))
Q=nx.petersen_graph()
N=[sorted(Q[i]) for i in range(10)]
autos=list(nx.algorithms.isomorphism.GraphMatcher(Q,Q).isomorphisms_iter())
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
                rem^=level;signs[side]|=level; z=0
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
    return frozenset(result)

T=[profiles(*f) for f in families]
def orient(t,p):return frozenset(tuple(r[i] for i in p) for r in t)
def minimal(xs):
    out=[]
    for x in sorted(set(xs),key=lambda s:(len(s),tuple(sorted(s)))):
        if not any(z<=x for z in out):out.append(x)
    return out
def run(ids,seconds):
    start=time.monotonic(); rng=random.Random(741)
    tables=[]; reps=[]
    for j in ids:
        for p in P:
            tt=orient(T[j],p)
            if tt not in tables:tables.append(tt);reps.append((families[j],p))
    L=len(tables);F=(1<<L)-1
    aut=[]
    for h in autos:
        trans=[]
        for i in range(10):
            p=tuple(next(k for k,u in enumerate(N[i]) if h[u]==v) for v in N[h[i]])
            trans.append((h[i],P.index(p)))
        aut.append(trans)
    tr=[[tables.index(orient(t,p)) for t in tables] for p in P]
    @lru_cache(None)
    def transmask(k,m):return sum(1<<tr[k][i] for i in bits(m))
    pool=IDPool()
    with Solver(name="g4") as col,Solver(name="m22") as master:
        edge={tuple(sorted(e)):i for i,e in enumerate(Q.edges())}
        def bit(v,u,t,k):return pool.id(("threshold",edge[min(u,v),max(u,v)],t,k))
        for v,u in Q.edges():
            for t,cap in [(1,2),(2,3)]:
                for k in range(1,cap):col.add_clause([-bit(v,u,t,k+1),bit(v,u,t,k)])
        def corner(v,u,s):
            k,c,d=s;ll=[]
            if k<2:ll.append(bit(v,u,0,0)*(1 if (k==0)==(v<u) else -1))
            for t,x,cap in ((1,c,2),(2,d,3)):
                if x<cap:
                    ll.append(-bit(v,u,t,x+1) if v<u else bit(v,u,t,cap-x))
            return ll
        sel=[[pool.id(("table",v,t)) for t in range(L)] for v in range(10)]
        look=[]
        for v in range(10):
            local=[]
            for j,t in enumerate(tables):
                boxes=minimal(frozenset(l for u,s in zip(N[v],r) for l in corner(v,u,s)) for r in t)
                aux=[]
                for b in boxes:
                    key=("box",v,b);isnew=key not in pool.obj2id
                    z=pool.id(key)
                    if isnew:
                        for l in b:col.add_clause([-z,l])
                    aux.append(z)
                col.add_clause([-sel[v][j]]+aux);local.append(boxes)
            look.append(local)
        lookup=IDPool()
        var=[[lookup.id((v,t)) for t in range(L)] for v in range(10)]
        for row in var:master.append_formula(CardEnc.equals(row,1,vpool=lookup,encoding=EncType.seqcounter).clauses)
        @lru_cache(None)
        def notin(v,m):
            allowed=[var[v][t] for t in bits(F^m)]
            if len(allowed)==1:return allowed[0]
            z=lookup.id(("outside",v,m))
            master.add_clause([-z]+allowed)
            return z
        def what(model):
            m=set(model)
            return tuple(sum(1<<t for t,boxes in enumerate(local) if any(b<=m for b in boxes)) for local in look)
        def ass(ms):return [sel[v][t] for v,m in enumerate(ms) for t in bits(m)]
        def generalized(layout):
            ms=[1<<x for x in layout]
            if not col.solve(assumptions=ass(ms)):return None
            cover=what(col.get_model()); vs=list(range(10));rng.shuffle(vs)
            # First maximize entire-fragment wildcards; then maximize
            # individual table options not already witnessed.
            for v in vs:
                if cover[v]==F:ms[v]=F;continue
                orig=ms[v];ms[v]=F
                if col.solve(assumptions=ass(ms)):cover=what(col.get_model())
                else:ms[v]=orig
            for v in vs:
                ms[v]|=cover[v]
                for t in bits(F^ms[v]):
                    if cover[v]>>t&1:ms[v]|=1<<t;continue
                    ms[v]|=1<<t
                    if col.solve(assumptions=ass(ms)):cover=what(col.get_model())
                    else:ms[v]^=1<<t
            assert all((m&c)==m for m,c in zip(ms,cover))
            return cover
        count=total=satchecks=0;seen=set();best=0
        while time.monotonic()-start<seconds and master.solve():
            m=set(master.get_model());layout=[next(t for t,x in enumerate(z) if x in m) for z in var]
            cover=generalized(layout)
            if cover is None:
                print("CANDIDATE, requires direct proof", [reps[j] for j in layout],flush=True);return
            count+=1
            boxes=set()
            for a in aut:
                b=[0]*10
                for i,(j,k) in enumerate(a):b[j]=transmask(k,cover[i])
                boxes.add(tuple(b))
            for b in boxes-seen:
                master.add_clause([notin(i,mask) for i,mask in enumerate(b) if mask!=F])
            seen.update(boxes)
            sz=1
            for mask in cover:sz*=mask.bit_count()
            best=max(best,sz)
        done=not master.solve()
        print("families",ids,"oriented distinct tables",L,"labelled table layouts",L**10,
              "ALL COVERED" if done else "incomplete","witnesses searched",count,
              "distinct certified boxes",len(seen),"largest single box",best,
              "elapsed",round(time.monotonic()-start,2),flush=True)

for ids,seconds in [((0,),18),((0,1),30),((0,2),30),((0,1,2),55),
                    ((0,3,4),58),((0,1,2,3,4,5,6),70)]:
    run(ids,seconds)
```

