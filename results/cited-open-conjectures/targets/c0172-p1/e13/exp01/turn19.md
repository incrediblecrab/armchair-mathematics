```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import base64, zlib, math, time
import numpy as np
import networkx as nx
from pysat.solvers import Solver

tic=time.monotonic()
cat={
    7:"c-lL4g*|L5HvkKH0=x",
    8:"c-m7;eZ}nd`U5Ld*IIT-&uDG{HS-0c",
    9:"c-mtW$;)DN1Q9$wuRk#AfCxd6)3aCwC-tmhWprA7gH>To>Mhnlp0j-H4q{<5*@Xm;%wuO{>RQV#Aaipim&(zm4_peoZqnR_ik{KjE*scNxs_&k{Nw=uC9E8O",
}
def graphs(n):
    b=(n*(n-1)//2+7)//8;raw=zlib.decompress(base64.b85decode(cat[n]))
    for off in range(0,len(raw),b):
        z=int.from_bytes(raw[off:off+b],"little")
        g=nx.empty_graph(n)
        g.add_edges_from(e for h,e in enumerate(combinations(range(n),2)) if z>>h&1)
        yield z,g

def mr(f):return min(f[i:]+f[:i] for i in range(len(f)))
def cyc(f):return min(mr(f),mr(f[::-1]))
def emb(fs):return min(tuple(sorted(mr(f) for f in fs)),tuple(sorted(mr(f[::-1]) for f in fs)))
def places(g):
    nb=[set(g[j]) for j in g];n=len(nb)
    v=max(range(n),key=lambda j:len(nb[j]));u=min(nb[v])
    drawn={v,u};states={emb(((v,u),))}
    while len(drawn)<n:
        x=max(set(range(n))-drawn,key=lambda a:(len(drawn&nb[a]),len(nb[a]),-a))
        for h,b in enumerate(sorted(nb[x]&drawn)):
            ns=set()
            for fs in states:
                for j,f in enumerate(fs):
                    for i,a in enumerate(f):
                        if a!=b:continue
                        t=f[i:]+f[:i];other=fs[:j]+fs[j+1:]
                        if not h:ns.add(emb(other+((b,x)+t,)))
                        else:
                            for q,z in enumerate(t):
                                if z==x:ns.add(emb(other+(t[:q+1],t[q:]+(b,))))
            states=ns
        drawn.add(x)
    out=set()
    for fs in states:
        for i,outer in enumerate(fs):
            others=fs[:i]+fs[i+1:]
            if all(len(f)>=3 and len(set(f))==len(f) for f in others):
                out.add((cyc(outer),tuple(sorted(map(cyc,others)))))
    return sorted(out)

def edge(a,b):return min(a,b),max(a,b)
@lru_cache(None)
def caps(k,t):
    # Return actual facial triples as well as added edges. Peeling the root
    # edge of a one-interior disk exposes the polygon (0,...,k-1,k).
    if k==2:return (((),()),) if not t else ()
    out=[]
    for j in range(1,k-1):
        split=([(0,j)] if j>1 else [])+([(j,k-1)] if j<k-2 else [])
        for s in range(t+1):
            A=tuple(range(j+1))+tuple(range(k,k+s))
            B=tuple(range(j,k))+tuple(range(k+s,k+t))
            for ea,ta in caps(j+1,s):
                for eb,tb in caps(k-j,t-s):
                    es=split+[edge(A[x],A[y]) for x,y in ea]+[edge(B[x],B[y]) for x,y in eb]
                    ts=[(0,j,k-1)]+[tuple(A[v] for v in q) for q in ta]+[tuple(B[v] for v in q) for q in tb]
                    out.append((tuple(sorted(es)),tuple(ts)))
    if t:
        for es,ts in caps(k+1,t-1):
            if (0,k-1) not in es:
                out.append((tuple(sorted(es+((0,k),(k-1,k)))),ts+((0,k,k-1),)))
    return tuple(out)

def cover(nb,ts):
    n=len(nb);m=len(ts);cs=[];V=range(n);F=range(m)
    sg=[3*n+1+v for v in V];tg=[4*n+1+i for i in F]
    def bit(v,q):return 3*v+q+1
    def gate(ns,on):
        if len(ns)>=3:
            for q in range(3):
                a=[bit(v,q) for v in ns]
                cs.append([-on]+a);cs.append([-on]+[-x for x in a])
        elif len(ns)==2:
            for c in range(4):
                cs.append([-on]+[(-1 if c>>q&1 else 1)*bit(v,q) for v in ns for q in (0,1)])
    for v in V:
        a,b,c=(bit(v,j) for j in range(3))
        cs.extend(((a,b,-c),(-a,-b,-c),(a,-b,c),(-a,b,c)))
        gate(nb[v],sg[v])
    for h,t in enumerate(ts):gate(t,tg[h])
    cs.extend(([-bit(0,0)],[-bit(0,1)],[-bit(1,1)]))
    nw=0
    with Solver(name='g3',bootstrap_with=cs) as S,Solver(name='m22') as M:
        def flags():
            model=set(S.get_model())
            w=tuple(int(bit(v,0) in model)+2*int(bit(v,1) in model) for v in V)
            return {i for i,t in enumerate(ts) if len({w[v] for v in t})==3},{
                v for v in V if len({w[u] for u in nb[v]})>=min(3,len(nb[v]))}
        if S.solve(assumptions=sg+tg):
            a,b=flags();assert len(a)==m and len(b)==n
            return 1,None
        for v in V:
            y=m+1+v;g=[h+1 for h,t in enumerate(ts) if v in t]
            for x in g:M.add_clause([-y,-x])
            M.add_clause([y]+g)
        while M.solve():
            model=set(M.get_model());on={i for i in F if i+1 in model}
            naked={v for v in V if m+1+v in model}
            if not S.solve(assumptions=[tg[i] for i in on]+[sg[v] for v in naked]):
                return nw,on
            good,ok=flags()
            locked={tg[i] for i in good}|{sg[v] for v in ok}
            for x in tg+sg:
                if x not in locked and S.solve(assumptions=[*locked,x]):
                    good,ok=flags();locked.update(tg[i] for i in good);locked.update(sg[v] for v in ok)
            assert on<=good and naked<=ok
            M.add_clause([i+1 for i in F if i not in good]+[m+1+v for v in V if v not in ok])
            nw+=1
    return nw,None

def independent(nb):
    # Direct integer sum-product count; no SAT, no symmetry restriction.
    n=len(nb);assert n<=30
    pc=np.array([i.bit_count() for i in range(16)],np.uint8);factors=[]
    for ns in nb:
        s=tuple(sorted(ns));arr=np.zeros((4,)*len(s),np.uint8)
        for i in range(len(s)):
            shp=[1]*len(s);shp[i]=4
            arr|=np.array([1,2,4,8],np.uint8).reshape(shp)
        factors.append((s,(pc[arr]>=min(3,len(s))).astype(np.int64)))
    remain=set(range(n));width=0
    while remain:
        v=min(remain,key=lambda x:(len(set().union(*(s for s,a in factors if x in s))),x))
        remain.remove(v)
        use=[(s,a) for s,a in factors if v in s]
        factors=[(s,a) for s,a in factors if v not in s]
        if not use:factors.append(((),np.array(4,dtype=np.int64)));continue
        s=tuple(sorted(set().union(*(t for t,a in use))))
        width=max(width,len(s));a=np.ones((4,)*len(s),np.int64)
        for t,b in use:a*=b.reshape(tuple(4 if u in t else 1 for u in s))
        factors.append((tuple(u for u in s if u!=v),a.sum(axis=s.index(v))))
    return math.prod(int(a) for s,a in factors),width

for n in (7,8):
    stats=Counter();hard=None
    for key,g in graphs(n):
        base=frozenset(edge(a,b) for a,b in g.edges());cache={}
        ps=places(g);aut=list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
        groups={}
        for outer,fs in ps:
            sig=len(outer)==3,min(tuple(sorted(cyc(tuple(p[x] for x in f)) for f in fs)) for p in aut)
            if sig not in groups:groups[sig]=[outer,fs,0]
            groups[sig][2]+=1
        for outer,fs,mult in groups.values():
            stats['placements']+=mult
            def scan(h,E,nv,ts):
                global hard
                if h<len(fs):
                    f=fs[h];k=len(f)
                    for t in range(1+(k>3)):
                        lab=f+tuple(range(nv,nv+t))
                        for extra,tri in caps(k,t):
                            add=frozenset(edge(lab[a],lab[b]) for a,b in extra)
                            if add&E:continue
                            T=tuple(tuple(sorted(lab[v] for v in q)) for q in tri)
                            scan(h+1,E|add,nv+t,ts+T)
                    return
                stats['legal skeletons']+=mult
                stats['all first masks']+=mult<<len(ts)
                if len(outer)==3:return
                stats['nonsphere skeletons']+=mult;stats['nonsphere masks']+=mult<<len(ts)
                ts=tuple(sorted(ts));sig=E,ts
                if sig not in cache:
                    nb=[set() for _ in range(nv)]
                    for a,b in E:nb[a].add(b);nb[b].add(a)
                    nw,bad=cover(nb,ts)
                    if bad is not None:
                        guard=[ts[j] for j in sorted(bad)]
                        for t in guard:
                            z=len(nb);nb.append(set(t))
                            for u in t:nb[u].add(z)
                        print("CANDIDATE outer",outer,"bounded triangles before guards",ts,
                              "guard",guard,flush=True)
                        count,width=independent(nb);assert count==0
                        print("independent unrestricted count",count,"elimination width",width,flush=True)
                        raise SystemExit
                    cache[sig]=nw
                nw=cache[sig]
                if hard is None or nw>hard[0]:hard=nw,key,outer,ts
            scan(0,base,n,())
    print("ALL zero-or-one-interior-per-hole disks, all bounded triangles independently guarded",
          "order",n,dict(stats),"largest word cover",hard,"elapsed",round(time.monotonic()-tic,2),flush=True)

# Find a genuinely nonspherical local obstruction involving consistency of
# two DISTINCT face centers. Minimize assembled order over all wheel layouts
# on the regenerated connected marked cores through order nine.
@lru_cache(None)
def words(n):
    if n==1:return ((0,),)
    return tuple(w+(c,) for w in words(n-1) for c in range(min(4,max(w)+2)))
pc=np.array([i.bit_count() for i in range(16)],np.uint8)
layouts=[]
for n in (7,8,9):
    for key,g in graphs(n):
        for outer,fs in places(g):
            holes=tuple(f for f in fs if len(f)>3)
            if len(outer)>3 and len(holes)>=2:
                layouts.append((n+len(holes),len(outer)!=len(set(outer)),n,key,outer,fs,holes,g))
layouts.sort(key=lambda t:t[:6])

def diagnose(g,holes):
    n=len(g);h=len(holes);Y=list(product(range(4),repeat=h));allY=(1<<len(Y))-1
    W=np.array(words(n),np.uint8);bits=1<<W
    old=np.column_stack([np.bitwise_or.reduce(bits[:,list(g[v])],axis=1) for v in range(n)])
    inc=[tuple(i for i,f in enumerate(holes) if v in f) for v in range(n)]
    demand=[min(3,len(g[v])+len(inc[v])) for v in range(n)]
    possible=np.ones(len(W),bool)
    for f in holes:possible &= pc[np.bitwise_or.reduce(bits[:,f],axis=1)]>=3
    for v in range(n):
        if not inc[v]:possible &= pc[old[:,v]]>=demand[v]
    @lru_cache(None)
    def row(v,o,j):
        rest=[a for a in inc[v] if a!=j]
        d=demand[v]-(j in inc[v])
        return sum(1<<l for l,y in enumerate(Y)
                   if (o|sum(1<<c for c in {y[a] for a in rest})).bit_count()>=d)
    def inter(rs):
        z=allY
        for r in rs:z&=r
        return z
    for ix in np.flatnonzero(possible):
        o=list(map(int,old[ix]));bad=[v for v in range(n) if o[v].bit_count()<demand[v]]
        rows=[row(v,o[v],-1) for v in bad]
        if inter(rows) or not all(rows):continue
        crit=[j for j in range(h) if inter(row(v,o[v],j) for v in bad)]
        if len(crit)<2:continue
        for k in range(2,len(bad)+1):
            for ids in combinations(range(len(bad)),k):
                if inter(rows[i] for i in ids):continue
                if not all(inter(rows[i] for i in ids if i!=d) for d in ids):continue
                vs=tuple(bad[i] for i in ids)
                hist=Counter(sum(1<<j for j,i in enumerate(ids) if rows[i]>>l&1) for l in range(len(Y)))
                assert hist[(1<<k)-1]==0
                miss=[Y[(x&-x).bit_length()-1] for d in ids for x in [inter(rows[i] for i in ids if i!=d)]]
                return tuple(map(int,W[ix])),vs,crit,sorted(hist.items()),miss
    return None

tested=set()
for N,outer_nonsimple,n,key,outer,fs,holes,g in layouts:
    sig=key,holes
    if sig in tested:continue
    tested.add(sig);got=diagnose(g,holes)
    if got:
        nb=[set(g[v]) for v in range(n)]+[set(f) for f in holes]
        for j,f in enumerate(holes,n):
            for v in f:nb[v].add(j)
        print("Nonsphere fixed-core obstruction, minimal assembled order in scanned family",N,
              "base edges",sorted(edge(a,b) for a,b in g.edges()),
              "outer",outer,"bounded",fs,"center rims",holes,
              "(fixed core word, minimal target list, individually essential face indices, pass-mask histogram, lifts omitting successive targets)",got,
              "independent unrestricted count and max scope",independent(nb),flush=True)
        break
else:
    print("No such two-essential-face nonsphere fixed word on",len(tested),"wheel geometries",flush=True)

print("tri/quad nonsphere placements",sum((4,12,32,156,724)),
      "representative tuples",sum((3552,656256,8968224,796542368,12676267008)),
      "finite seed tuples",sum((2112876025848407430000,78739096330624100239159031250,
         298590265671698725806064617348750,22388151321381256963357181429504094367500,
         60114147396294861275053385952170439826826250)),
      "elapsed",round(time.monotonic()-tic,2),flush=True)
```
