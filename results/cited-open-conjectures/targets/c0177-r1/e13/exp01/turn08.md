```python
from base64 import b85decode, b85encode
from zlib import decompress, compress
from collections import Counter, defaultdict, deque
from itertools import combinations
from hashlib import sha256
from time import monotonic
import networkx as nx
from pysat.solvers import Glucose4

blob = 'c-qaC%MyYx3`O_;)FpJB;<%_Yen1^vI3xeRw}qmVhtv?NUGQkra7dHfx_r>t!jBRM92J>D<2{aWvu+8d0-}|$$Blb<aC`mL_SRKw>3o^iX=m+x7Qw2y`!85(w`kmUbs`@@h>yPHqY>XFbNs4c@hN`Aix1h)H@q*LuX2%>&p&9X{8P?@mgiHM>VwOdTE7J9I0t;!A>S!;{fgAbhJ0!DK@0h(e$@X`^KaAs>?ezv{Nw0{n&yK{{IFlEA1nA0^dsV9=!cy<UrhEFC7>UCeY5@i!~gNE@6Qu_ruiui%j6TyzY$-Ye;oY~tzVJ)*pP1_ejNSC*#B7iA<Y--N009bV~=5Z'

def edge(a,b):
    return min(a,b),max(a,b)

def adjacency(n,E):
    g=[[] for _ in range(n)]
    for a,b in E:
        assert 0<=a<b<n
        g[a].append(b);g[b].append(a)
    assert all(len(set(ns))==len(ns)==3 for ns in g)
    return tuple(tuple(sorted(ns)) for ns in g)

def edges(g):
    return frozenset((u,v) for u,ns in enumerate(g) for v in ns if u<v)

def ring(j,links):
    P=[p for p in combinations(range(5),2) if p not in [(0,1),(2,3)]]
    E=set();ports=[]
    for i in range(5):
        ix={p:8*i+k for k,p in enumerate(P)}
        E.update(edge(ix[p],ix[q]) for p,q in combinations(P,2) if set(p).isdisjoint(q))
        ports.append(([ix[(2,4)],ix[(3,4)]],[ix[(0,4)],ix[(1,4)]]))
    for i in range(5):
        a,b=ports[i][1];c,d=ports[(i+1)%5][0]
        E.add(edge(a,c))
        if i<j:E.update([edge(b,40+i),edge(40+i,d)])
        else:E.add(edge(b,d))
    E.update(edge(40+a,40+b) for a,b in links)
    return adjacency(1+max(max(e) for e in E),E)

def distances(g):
    n=len(g);rows=[]
    for u in range(n):
        d=[-1]*n;d[u]=0;q=[u]
        for v in q:
            for w in g[v]:
                if d[w]<0:d[w]=1+d[v];q.append(w)
        if len(q)!=n:return None
        rows.append(d)
    return rows

def canon(g,ds):
    n=len(g)
    def rank(ss):
        ix={s:i for i,s in enumerate(sorted(set(ss)))}
        return [ix[s] for s in ss]
    def branch(c):
        k=len(set(c))
        while k<n:
            c=rank([(c[u],*sorted(c[v] for v in g[u])) for u in range(n)])
            h=len(set(c))
            if h==k:break
            k=h
        if k==n:
            return bytes(z for u in sorted(range(n),key=c.__getitem__)
                         for z in sorted(c[v] for v in g[u]))
        cell=min((s,t) for t,s in Counter(c).items() if s>1)[1]
        return min(branch(c[:u]+[k]+c[u+1:]) for u in range(n) if c[u]==cell)
    return branch(rank([tuple(sorted(row)) for row in ds]))

def graph6(g):
    h=nx.Graph();h.add_nodes_from(range(len(g)));h.add_edges_from(edges(g))
    return nx.to_graph6_bytes(h,header=False).strip().decode()

def check_rup(F,proof):
    db=[];occ=defaultdict(list);units=[]
    def add(c):
        for x in c:occ[x].append(len(db))
        if len(c)==1:units.append(c[0])
        db.append(tuple(c))
    for c in F:add(c)
    steps=0
    for line in proof:
        if line.startswith("d "):continue
        row=list(map(int,line.split()))
        assert row[-1]==0 and 0 not in row[:-1]
        c=row[:-1];truth=set();q=deque(units+[-x for x in c]);clash=False
        while q and not clash:
            x=q.popleft()
            if -x in truth:clash=True;break
            if x in truth:continue
            truth.add(x)
            for i in occ[-x]:
                s=db[i]
                if any(v in truth for v in s):continue
                rem=[v for v in s if -v not in truth]
                if not rem:clash=True;break
                if len(rem)==1:q.append(rem[0])
        assert clash,("non-RUP addition",steps+1,c)
        steps+=1
        if not c:return steps
        add(c)
    raise AssertionError("no checked empty clause")

def test(g,ds):
    n=len(g);R=(1,1,2,3);F=[]
    for u in range(n):
        X=[4*u+i+1 for i in range(4)]
        F.append(X);F.extend([-a,-b] for a,b in combinations(X,2))
        for v in range(u+1,n):
            d=ds[u][v]
            if d<=3:F.extend([-X[i],-(4*v+i+1)] for i,r in enumerate(R) if d<=r)
    with Glucose4(bootstrap_with=F) as s:
        if not s.solve():
            with Glucose4(bootstrap_with=F,with_proof=True) as p:
                assert not p.solve()
                proof=p.get_proof()
            print("COUNTEREXAMPLE graph6",graph6(g),"clauses",len(F),
                  "checked RUP additions",check_rup(F,proof),
                  "proof zlib/base85",b85encode(compress("\n".join(proof).encode(),9)).decode(),
                  flush=True)
            raise SystemExit
        m=set(s.get_model())
    classes=[[i for i in range(4) if 4*u+i+1 in m] for u in range(n)]
    assert all(len(c)==1 for c in classes)
    c=[x[0] for x in classes]
    for u in range(n):
        z={u}
        for _ in range(R[c[u]]):z|={v for w in z for v in g[w]}
        assert all(c[v]!=c[u] for v in z-{u})
    side={}
    for u in range(n):
        if c[u]>=2 or u in side:continue
        side[u]=0;q=[u]
        for w in q:
            for v in g[w]:
                if c[v]>=2:continue
                if v not in side:
                    side[v]=1-side[w];q.append(v)
                assert side[v]!=side[w]
    return "".join("ABCD"[i] for i in c)

def factors(g):
    n=len(g);mate=[-1]*n
    def rec(mask,M):
        if not mask:
            rem=set(range(n));cycles=[]
            while rem:
                u=min(rem);p=mate[u];cy=[]
                while u in rem:
                    rem.remove(u);cy.append(u)
                    p,u=u,next(v for v in g[u] if v!=p and v!=mate[u])
                assert u==cy[0]
                cycles.append(tuple(cy))
            yield tuple(M),tuple(cycles)
            return
        b=mask&-mask;u=b.bit_length()-1
        for v in g[u]:
            if mask>>v&1:
                mate[u]=v;mate[v]=u;M.append((u,v))
                yield from rec(mask^b^(1<<v),M)
                M.pop()
    yield from rec((1<<n)-1,[])

seeds=[]
for line in decompress(b85decode(blob)).splitlines():
    h=nx.from_graph6_bytes(line)
    seeds.append(adjacency(len(h),[edge(u,v) for u,v in h.edges()]))
assert len(seeds)==21 and seeds[0]==ring(4,[(0,1),(2,3)])
seeds.extend([ring(4,[(0,2),(1,3)]),ring(4,[(0,3),(1,2)]),
              ring(5,[(0,1),(2,5),(3,5),(4,5)]),ring(5,[(0,2),(1,5),(3,5),(4,5)])])
seedkeys=set();diam=[]
for g in seeds:
    ds=distances(g);k=canon(g,ds)
    assert k not in seedkeys
    seedkeys.add(k);diam.append(max(map(max,ds)));test(g,ds)
print("All 25 seed witnesses verified before switching.",flush=True)

seen=set();first21=set();totals=Counter();hist=Counter()
bestdrop=-100;example=None;digest=sha256();start=monotonic()
for si,g in enumerate(seeds):
    n=len(g);E=edges(g);odd=Counter();pairs=Counter()
    for M,cycles in factors(g):
        t=sum(len(c)%2 for c in cycles);odd[t]+=1
        if t==4:pairs.update(combinations(M,2))
    if si<21:assert min(odd)==4
    local=set();stat=Counter();diamchange=Counter()
    for (e,f),mult in sorted(pairs.items()):
        (a,b),(c,d)=e,f
        for new in [(edge(a,c),edge(b,d)),(edge(a,d),edge(b,c))]:
            stat["attempts"]+=mult
            if any(x in E for x in new):continue
            h=adjacency(n,(E-{e,f})|set(new));ds=distances(h)
            if ds is None:continue
            stat["valid"]+=mult;stat["valid_labelled"]+=1
            k=canon(h,ds)
            if k in local:continue
            local.add(k);diam2=max(map(max,ds));drop=diam[si]-diam2
            diamchange[(drop>0)-(drop<0)]+=1
            if k in seen:continue
            seen.add(k);word=test(h,ds);hist[(n,word.count("D"))]+=1
            digest.update(bytes([si,*e,*f,*new[0],*new[1]])+word.encode()+b"\n")
            stat["new_checked"]+=1
            if drop>bestdrop and k not in seedkeys:
                bestdrop=drop
                example=(si,e,f,new,diam[si],diam2,graph6(h),word)
    assert stat["attempts"]==odd[4]*(n//2)*(n//2-1)
    stat["four_odd_factors"]=odd[4];totals.update(stat)
    print("seed",si,"odd-count histogram",dict(sorted(odd.items())),"switches",dict(stat),
          "distinct",len(local),"diameter smaller/equal/larger",
          [diamchange[x] for x in (1,0,-1)],flush=True)
    if si==20:
        first21=seen.copy()
        print("21-seed subtotal",dict(totals),"distinct",len(first21),flush=True)
print("ALL",dict(totals),"distinct",len(seen),"by order",dict(Counter(len(k)//3 for k in seen)),
      "witness |D| by order",dict(sorted(hist.items())),
      "certificate-stream SHA256",digest.hexdigest(),"seconds",round(monotonic()-start,1))
si,e,f,new,old_d,new_d,line,word=example
M,cs=next((M,cs) for M,cs in factors(seeds[si])
          if e in M and f in M and sum(len(c)%2 for c in cs)==4)
print("MAXIMUM OBSERVED DIAMETER DROP EXAMPLE",example,
      "unchanged factor cycles",cs,"complementary seed matching",M)
```
