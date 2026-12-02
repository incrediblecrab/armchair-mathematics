```python
from base64 import b85decode, b85encode
from zlib import decompress, compress
from collections import Counter, defaultdict, deque
from itertools import combinations
from hashlib import sha256
from time import monotonic
import networkx as nx
from pysat.solvers import Glucose4

blobs = [
'c-qaC%MyYx3`O_;)FpJB;<%_Yen1^vI3xeRw}qmVhtv?NUGQkra7dHfx_r>t!jBRM92J>D<2{aWvu+8d0-}|$$Blb<aC`mL_SRKw>3o^iX=m+x7Qw2y`!85(w`kmUbs`@@h>yPHqY>XFbNs4c@hN`Aix1h)H@q*LuX2%>&p&9X{8P?@mgiHM>VwOdTE7J9I0t;!A>S!;{fgAbhJ0!DK@0h(e$@X`^KaAs>?ezv{Nw0{n&yK{{IFlEA1nA0^dsV9=!cy<UrhEFC7>UCeY5@i!~gNE@6Qu_ruiui%j6TyzY$-Ye;oY~tzVJ)*pP1_ejNSC*#B7iA<Y--N009bV~=5Z',
'c-p0ru?~Yk2!{8*6d*R#IM7SFqjBiaq3^#HxYM&!hh8F)Uk<(>UmMgTpsWnYpoXeUFoN+C9{{5u0$HoBlH@BrJ&Yy9RHJ4k53D5%__)4b%{ExC&yxrB=bm)~^n=^w^(S967Hbn8Ax_B`v-wV)uU?|0#G2J+*I#^i<id{SwqbE|LSpEA3$zAo4XfIR8Cr7e65k%u@SNI%x)(f+Y5UX6ChwiT*;0Og^SK?`Q}!OkA)&+`Q3a(~j^0bw_LruP2@-Qk@M$PFwm!iQGCFx0a(fhuU6U7Mbz|i{@m=`?|GlT6',
'c-p;@F$;r042Adpsh4YnLmX0}dn^te9Q^-VlbnY_K`B^o2uXZ-es`G|<zxs8gBYSD!U+wO2mb(a0SS<FQI}SZG`%e}y*HEBu6cRJ(uaWSK&m5QLnZH83+9bS=<Zk#jkih9<clAl%QybShXX#Rxt_0xb@%<mDx#hJ%4YO0?}snG;(HBWFtTBpEe0FTDJvP@fW^QUM|C|`cc_IfZ%MO-FziD3OzT|=J7lxplDF22d$UG+-tv6_1kC&5'
]
R=(1,1,2,3)

def edge(a,b):
    return (a,b) if a<b else (b,a)

def adjacency(n,E):
    g=[[] for _ in range(n)]
    for u,v in E:
        assert 0<=u<v<n
        g[u].append(v);g[v].append(u)
    assert all(len(s)==len(set(s))==3 for s in g)
    return tuple(tuple(sorted(s)) for s in g)

def edges(g):
    return frozenset((u,v) for u,ns in enumerate(g) for v in ns if u<v)

def graph6(g):
    h=nx.Graph()
    h.add_nodes_from(range(len(g)));h.add_edges_from(edges(g))
    return nx.to_graph6_bytes(h,header=False).strip().decode()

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

def canonical(g,d):
    n=len(g)
    def rank(s):
        ix={x:i for i,x in enumerate(sorted(set(s)))}
        return [ix[x] for x in s]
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
    return branch(rank([bytes(sorted(row)) for row in d]))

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

def bipartite(g,low):
    side={}
    for u in low:
        if u in side:continue
        side[u]=0;q=[u]
        for w in q:
            for v in g[w]:
                if v not in low:continue
                if v not in side:
                    side[v]=1-side[w];q.append(v)
                elif side[v]==side[w]:return False
    return True

def check_rup(F,proof):
    db=[];occ=defaultdict(list);units=[];steps=0
    def add(c):
        for x in c:occ[x].append(len(db))
        if len(c)==1:units.append(c[0])
        db.append(tuple(c))
    for c in F:add(c)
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
        assert clash,("non-RUP clause",steps+1,c)
        steps+=1
        if not c:return steps
        add(c)
    raise AssertionError("no checked empty clause")

def test(g,d):
    n=len(g);F=[]
    for u in range(n):
        X=[4*u+i+1 for i in range(4)]
        F.append(X);F.extend([-a,-b] for a,b in combinations(X,2))
        for v in range(u+1,n):
            dist=d[u][v]
            if dist<=3:
                F.extend([-X[i],-(4*v+i+1)] for i,r in enumerate(R) if dist<=r)
    with Glucose4(bootstrap_with=F) as s:
        if not s.solve():
            with Glucose4(bootstrap_with=F,with_proof=True) as p:
                assert not p.solve()
                proof=p.get_proof()
            print("COUNTEREXAMPLE graph6",graph6(g),"CNF clauses",len(F),
                  "verified RUP additions",check_rup(F,proof),
                  "zlib/base85 proof",b85encode(compress("\n".join(proof).encode(),9)).decode(),
                  flush=True)
            raise SystemExit
        m=set(s.get_model())
    cl=[[i for i in range(4) if 4*u+i+1 in m] for u in range(n)]
    assert all(len(a)==1 for a in cl);c=[a[0] for a in cl]
    for u in range(n):
        reach={u}
        for _ in range(R[c[u]]):reach|={v for w in reach for v in g[w]}
        assert all(c[v]!=c[u] for v in reach-{u})
    assert bipartite(g,{u for u in range(n) if c[u]<2})
    return "".join("ABCD"[i] for i in c)

def cyclic_connectivity_at_least_four(g):
    E=sorted(edges(g));ix={e:i for i,e in enumerate(E)}
    q=[0];pa={0:None};dep={0:0};tree=set()
    for u in q:
        for v in g[u]:
            if v not in pa:
                pa[v]=u;dep[v]=1+dep[u];q.append(v);tree.add(edge(u,v))
    assert len(q)==len(g)
    sig=[0]*len(E)
    for k,(u,v) in enumerate(sorted(set(E)-tree)):
        b=1<<k;sig[ix[edge(u,v)]]=b
        while u!=v:
            if dep[u]<dep[v]:u,v=v,u
            sig[ix[edge(u,pa[u])]]|=b;u=pa[u]
    if 0 in sig or len(set(sig))<len(sig):return False
    ids={b:i for i,b in enumerate(sig)}
    for i,j in combinations(range(len(E)),2):
        k=ids.get(sig[i]^sig[j],-1)
        if k>j and not(set(E[i])&set(E[j])&set(E[k])):return False
    return True

lines=[line for blob in blobs for line in decompress(b85decode(blob)).splitlines()]
assert len(lines)==31
data=[];seedkeys=set();allf=Counter();start=monotonic()
for line in lines:
    h=nx.from_graph6_bytes(line)
    g=adjacency(len(h),[edge(u,v) for u,v in h.edges])
    d=distances(g);assert len(g)==44 and d is not None
    k=canonical(g,d);assert k not in seedkeys;seedkeys.add(k)
    assert cyclic_connectivity_at_least_four(g)
    for u,v in combinations(range(44),2):
        common=set(g[u]).intersection(g[v])
        assert len(common)<=1 and (not common or v not in g[u])
    w=test(g,d)
    pairs=Counter();odd=Counter()
    for M,cycles in factors(g):
        t=sum(len(c)%2 for c in cycles);odd[t]+=1
        if t==4:pairs.update(combinations(M,2))
    assert min(odd)==4
    allf.update(odd)
    data.append((g,w,pairs,odd))
print("ALL 31 order-44 seeds passed before switching; factor counts by number of odd cycles",
      dict(sorted(allf.items())),"seed-list SHA256",sha256(b"\n".join(lines)).hexdigest(),flush=True)

seen=set();total=Counter();damage=Counter();dhist=Counter();example=None
for si,(g,seedword,pairs,odd) in enumerate(data):
    E=edges(g);local=set();stat=Counter()
    cpp=list(combinations([u for u in range(44) if seedword[u]=="C"],2))
    dpp=list(combinations([u for u in range(44) if seedword[u]=="D"],2))
    low={u for u in range(44) if seedword[u] in "AB"}
    for (e,f),mult in sorted(pairs.items()):
        (a,b),(c,d)=e,f
        for new in [(edge(a,c),edge(b,d)),(edge(a,d),edge(b,c))]:
            stat["attempts"]+=mult
            if any(x in E for x in new):continue
            h=adjacency(44,(E-{e,f})|set(new));ds=distances(h)
            if ds is None:continue
            stat["valid"]+=mult;stat["valid_labelled"]+=1
            # This diagnostic is not a packing-colourability screen.
            cbad=any(ds[u][v]<=2 for u,v in cpp)
            dbad=any(ds[u][v]<=3 for u,v in dpp)
            bbad=not bipartite(h,low)
            damage[(cbad,dbad,bbad)]+=1
            k=canonical(h,ds)
            if k in local:continue
            local.add(k)
            if k in seen:continue
            seen.add(k);word=test(h,ds)
            stat["new_checked"]+=1;dhist[word.count("D")]+=1
            if cbad and dbad and bbad and example is None and k not in seedkeys:
                M,cs=next((M,cs) for M,cs in factors(g) if e in M and f in M and
                          sum(len(x)%2 for x in cs)==4)
                cu,cv=next((u,v) for u,v in cpp if ds[u][v]<=2)
                du,dv=next((u,v) for u,v in dpp if ds[u][v]<=3)
                lowgraph=nx.Graph()
                lowgraph.add_nodes_from(low)
                lowgraph.add_edges_from((u,v) for u,v in edges(h) if u in low and v in low)
                oddcycle=next(x for x in nx.cycle_basis(lowgraph) if len(x)%2)
                example=(si,seedword,e,f,new,cs,(cu,cv,ds[cu][cv]),(du,dv,ds[du][dv]),
                         oddcycle,graph6(h),word)
    assert stat["attempts"]==odd[4]*22*21
    stat["four_odd_factors"]=odd[4]
    total.update(stat)
    print("seed",si,"four-odd factors",odd[4],"valid labelled",stat["valid_labelled"],
          "distinct",len(local),"new",stat["new_checked"],"elapsed",round(monotonic()-start,1),
          flush=True)
    if si==20:assert len(seen)==36471
print("CENSUS SWITCH TOTAL",dict(total),"distinct",len(seen),"seeds amongst outputs",len(seen&seedkeys),
      "verified witness |D| histogram (not minima)",dict(sorted(dhist.items())))
print("SEED-WITNESS DAMAGE per labelled valid switch, separately for each seed;",
      "key = (C conflict, D conflict, nonbipartite residual)",dict(sorted(damage.items())))
print("TRIPLE DAMAGE EXAMPLE",example)
print("SORTED CANONICAL TARGET KEYS SHA256",sha256(b"".join(sorted(seen))).hexdigest())
```
