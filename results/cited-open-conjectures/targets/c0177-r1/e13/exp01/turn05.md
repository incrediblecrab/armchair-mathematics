```python
from collections import Counter, defaultdict, deque
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.solvers import Glucose4

# Build a reproducible census of Petersen-pole rings with four or five
# obstructed junctions. Unlike the small-order census, this includes
# graphs for which every 2-factor has at least four odd cycles.
def edge(a,b):
    return min(a,b),max(a,b)

def ring(junctions, links):
    # Petersen vertices are lexicographic 2-subsets; remove 01 and 23.
    P=list(combinations(range(5),2))
    rest=[p for p in P if p not in [(0,1),(2,3)]]
    E=set()
    ports=[]
    for i in range(5):
        ix={p:8*i+j for j,p in enumerate(rest)}
        E.update(edge(ix[p],ix[q]) for p,q in combinations(rest,2) if not set(p)&set(q))
        ports.append(([ix[(2,4)],ix[(3,4)]],[ix[(0,4)],ix[(1,4)]]))
    for i in range(5):
        a,b=ports[i][1]
        c,d=ports[(i+1)%5][0]
        E.add(edge(a,c))
        if i<junctions:
            E.update([edge(b,40+i),edge(40+i,d)])
        else:
            E.add(edge(b,d))
    E.update(edge(40+a,40+b) for a,b in links)
    n=1+max(v for e in E for v in e)
    return adj(n,E)

def adj(n,E):
    x=[[] for _ in range(n)]
    for u,v in E:
        assert u!=v
        x[u].append(v); x[v].append(u)
    assert all(len(set(ns))==len(ns)==3 for ns in x)
    return tuple(tuple(sorted(ns)) for ns in x)

def distances(G):
    n=len(G)
    ds=[]
    for u in range(n):
        d=[n]*n
        d[u]=0
        q=[u]
        for v in q:
            for w in G[v]:
                if d[w]==n:
                    d[w]=1+d[v]
                    q.append(w)
        if len(q)!=n: return None
        ds.append(d)
    return ds

def key(G,ds):
    # Exact canonical form: invariant distance-shell partition, equitable
    # refinement, then exhaustive individualization of an invariant cell.
    n=len(G)
    def ranks(signatures):
        ix={s:i for i,s in enumerate(sorted(set(signatures)))}
        return [ix[s] for s in signatures]
    init=ranks([tuple(sorted(Counter(row).items())) for row in ds])
    def rec(c):
        k=len(set(c))
        while k<n:
            sig=[(c[u],*sorted(c[v] for v in G[u])) for u in range(n)]
            c=ranks(sig)
            kk=len(set(c))
            if kk==k: break
            k=kk
        if k==n:
            seq=sorted(range(n),key=c.__getitem__)
            return bytes(z for u in seq for z in sorted(c[v] for v in G[u]))
        cnt=Counter(c)
        j=min((s,t) for t,s in cnt.items() if s>1)[1]
        opts=[]
        for u in range(n):
            if c[u]==j:
                cc=c.copy(); cc[u]=k
                opts.append(rec(cc))
        return min(opts)
    return rec(init)

def g6(G):
    h=nx.Graph()
    h.add_nodes_from(range(len(G)))
    h.add_edges_from((u,v) for u,ns in enumerate(G) for v in ns if u<v)
    return nx.to_graph6_bytes(h,header=False).decode().strip()

def rup(F,proof):
    db=[tuple(c) for c in F]
    occ=defaultdict(list); units=[]
    for i,c in enumerate(db):
        for x in c: occ[x].append(i)
        if len(c)==1: units.append(c[0])
    count=0
    for ln in proof:
        if ln.startswith("d "): continue
        a=list(map(int,ln.split()))
        assert a[-1]==0 and 0 not in a[:-1]
        c=a[:-1]
        q=deque(units+[-x for x in c])
        yes=set()
        clash=False
        while q and not clash:
            x=q.popleft()
            if -x in yes: clash=True; break
            if x in yes: continue
            yes.add(x)
            for i in occ[-x]:
                s=db[i]
                if any(v in yes for v in s): continue
                rem=[v for v in s if -v not in yes]
                if not rem: clash=True; break
                if len(rem)==1: q.append(rem[0])
        assert clash, ("non-RUP addition",count+1,c)
        count+=1
        if not c: return count
        for x in c: occ[x].append(len(db))
        if len(c)==1: units.append(c[0])
        db.append(tuple(c))
    raise AssertionError("no verified empty clause")

def test(G,ds):
    n=len(G); radii=(1,1,2,3); F=[]
    for u in range(n):
        x=[4*u+j+1 for j in range(4)]
        F.append(x)
        F.extend([-a,-b] for a,b in combinations(x,2))
        for v in range(u+1,n):
            d=ds[u][v]
            if d<=3:
                F.extend([-x[j],-(4*v+j+1)] for j,r in enumerate(radii) if d<=r)
    with Glucose4(bootstrap_with=F) as s:
        if not s.solve():
            with Glucose4(bootstrap_with=F,with_proof=True) as p:
                assert not p.solve()
                proof=p.get_proof()
            print("COUNTEREXAMPLE",g6(G),len(F),rup(F,proof),proof,flush=True)
            raise SystemExit
        m=set(s.get_model())
    classes=[[j for j in range(4) if 4*u+j+1 in m] for u in range(n)]
    assert all(len(c)==1 for c in classes)
    color=[c[0] for c in classes]
    for u in range(n):
        reach={u}
        for _ in range(radii[color[u]]):
            reach |= {v for w in reach for v in G[w]}
        assert all(color[v]!=color[u] for v in reach-{u})
    # Compute bipartiteness independently, without using the A/B labels.
    side={}
    for u in range(n):
        if color[u]>=2 or u in side: continue
        side[u]=0; q=[u]
        for w in q:
            for v in G[w]:
                if color[v]>=2: continue
                if v not in side:
                    side[v]=1-side[w]; q.append(v)
                assert side[v]!=side[w]
    return "".join("ABCD"[j] for j in color)

def all_matchings(G):
    n=len(G)
    def rec(mask,M):
        if not mask:
            yield tuple(M)
            return
        b=mask&-mask; u=b.bit_length()-1
        for v in G[u]:
            if mask>>v&1:
                M.append((u,v))
                yield from rec(mask^b^(1<<v),M)
                M.pop()
    yield from rec((1<<n)-1,[])

def cycles(G,M):
    mate=dict(M); mate.update((v,u) for u,v in M)
    unseen=set(range(len(G))); lens=[]
    while unseen:
        u=next(iter(unseen)); prev=mate[u]; k=0
        while u in unseen:
            unseen.remove(u); k+=1
            prev,u=u,next(v for v in G[u] if v!=prev and v!=mate[u])
        lens.append(k)
    return tuple(sorted(lens))

# Four junctions: all three perfect matchings of their spare ports.
# Five junctions: one extra vertex takes three spare ports, and the
# other two are matched. The pair is adjacent or nonadjacent on C5.
cases=[
    (4,[(0,1),(2,3)]),(4,[(0,2),(1,3)]),(4,[(0,3),(1,2)]),
    (5,[(0,1),(2,5),(3,5),(4,5)]),(5,[(0,2),(1,5),(3,5),(4,5)])
]
seeds=[]; seedkeys=set()
for j,links in cases:
    G=ring(j,links); ds=distances(G); k=key(G,ds)
    if k in seedkeys: continue
    seedkeys.add(k)
    word=test(G,ds)
    print("SEED",j,links,"g6",g6(G),"witness",word,flush=True)
    seeds.append(G)

seen=set()
for si,G in enumerate(seeds):
    start=monotonic(); n=len(G)
    E=frozenset((u,v) for u in range(n) for v in G[u] if u<v)
    odd=Counter(); patterns=Counter(); pairs=Counter()
    for M in all_matchings(G):
        lens=cycles(G,M); t=sum(l%2 for l in lens); odd[t]+=1
        if t==4:
            patterns[lens]+=1
            pairs.update(combinations(M,2))
    stat=Counter(); local=set(); sample=None; histogram=Counter()
    for (e,f),mult in pairs.items():
        a,b=e; c,d=f
        for add in [(edge(a,c),edge(b,d)),(edge(a,d),edge(b,c))]:
            stat["attempts_with_multiplicity"]+=mult
            if any(h in E for h in add): continue
            H=adj(n,(E-{e,f})|set(add))
            ds=distances(H)
            if ds is None: continue
            stat["valid_with_multiplicity"]+=mult
            stat["distinct_labelled_valid"]+=1
            k=key(H,ds); local.add(k)
            if k in seen: continue
            seen.add(k)
            word=test(H,ds)
            histogram[word.count("D")]+=1
            if sample is None and k not in seedkeys:
                sample=(e,f,add,g6(H),word)
    print("SWITCH",si,"2-factors by odd count",dict(sorted(odd.items())),
          "four-odd patterns",dict(patterns),"counts",dict(stat),
          "distinct iso",len(local),"new checked",sum(histogram.values()),
          "witness |D|",dict(sorted(histogram.items())),"sample",sample,
          "seconds",round(monotonic()-start,1),flush=True)
print("GLOBAL distinct switch isomorphism classes verified:",len(seen))
```
