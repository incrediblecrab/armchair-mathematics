```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
import time
import networkx as nx
from pysat.solvers import Minisat22

cases={29:[0],34:[0],40:[0],42:[0],44:[0,1],45:[0],46:[0,512],
       48:[0,1],49:[0,512],50:[0,2,266],51:[0,2,19,32,183,608,1023],
       52:[0,1,15,19,183,191,511,1023]}
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def edge(B,i,j):
    B[i]|=1<<j
    B[j]|=1<<i

def inner(B,S):
    return sum(((B[u]>>v)&1)<<i for i,(u,v) in enumerate(combinations(S,2)))

def connected(B,s):
    seen=s&-s
    while seen:
        new=seen
        for v in bits(seen):
            new|=B[v]&s
        if new==seen:
            return seen==s
        seen=new
    return False

# Restrictions of labelled P6, preserving both the edge and the nonedge
# possibilities between the last two vertices.
template={}
for h in (4,5):
    T=defaultdict(set)
    for p in permutations(range(6)):
        if p[0]>p[-1]:
            continue
        key=sum(1<<j for j,(u,v) in enumerate(combinations(range(h),2))
                if abs(p[u]-p[v])==1)
        vals=tuple(sum(1<<u for u in range(h) if abs(p[u]-p[i])==1)
                   for i in range(h,6))
        T[key].add(vals+(int(abs(p[4]-p[5])==1),) if h==4 else vals)
    template[h]=T

@lru_cache(None)
def project(n,S):
    used=sum(1<<i for i in S)
    free=((1<<n)-1)^used
    a=free
    multi=1
    while a:
        multi|=1<<a
        a=(a-1)&free
    return [multi<<sum(1<<S[j] for j in bits(m)) for m in range(1<<len(S))]

def mk_palette(B,priv,m,allowed):
    n=len(B)
    pm=list(combinations(range(len(priv)),2))
    loc={1<<d:i for i,d in enumerate(priv)}
    def recolor(repl,xy):
        def val(i,j,k):
            if i in repl and j in repl:
                return xy
            if i in repl:
                return repl[i]>>(5+j)&1
            if j in repl:
                return repl[j]>>(5+i)&1
            return m>>k&1
        return sum(val(i,j,k)<<k for k,(i,j) in enumerate(pm))
    valid=0
    for t in range(1,1<<n):
        if not t&31:
            continue
        p=loc.get(t&31)
        if p is None or recolor({p:t},0) in allowed:
            valid|=1<<t
    for S in combinations(range(n),5):
        g=project(n,S)
        for (u,) in template[5][inner(B,S)]:
            valid&=~g[u]
    tr=list(bits(valid))
    index={t:i for i,t in enumerate(tr)}
    allT=(1<<len(tr))-1
    rel=[[allT for _ in tr] for _ in range(2)]
    for S in combinations(range(n),4):
        patterns=template[4][inner(B,S)]
        if not patterns:
            continue
        g=project(n,S)
        compact=[sum(1<<index[t] for t in bits(a&valid)) for a in g]
        for u,v,e in patterns:
            if compact[v]:
                keep=~compact[v]
                for i in bits(compact[u]):
                    rel[e][i]&=keep
    private=[(i,loc[t&31]) for i,t in enumerate(tr) if t&31 in loc]
    for (i,p),(j,q) in combinations(private,2):
        if p==q:
            continue
        r={p:tr[i],q:tr[j]}
        for e in (0,1):
            if recolor(r,e) not in allowed:
                rel[e][i]&=~(1<<j)
                rel[e][j]&=~(1<<i)
    assert all(not ((rel[e][i]>>j ^ rel[e][j]>>i)&1)
               for e in (0,1) for i in range(0,len(tr),7) for j in range(0,i,11))
    return tr,rel

def gated_game(B,tr,adj,allowed):
    n=len(B)
    cl=[a|1<<v for v,a in enumerate(B)]
    bb=(1<<n)-1
    closed=[a|(sum(1<<i for i,t in enumerate(tr) if t>>v&1)<<n)
            for v,a in enumerate(cl)]
    closed.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(tr,adj)))
    cs=list(combinations(range(n),3))
    ix={c:i for i,c in enumerate(cs)}
    moves=[{ix[u] for p in product(*(bits(cl[v]) for v in c))
            if (u:=tuple(sorted(p))) in ix} for c in cs]
    full=bb|(allowed<<n)
    safe=[full&~(closed[a]|closed[b]|closed[c]) for a,b,c in cs]
    while all(safe):
        pre={}
        for s in set(safe):
            p=0
            for v in bits(s):
                p|=closed[v]
                if p&full==full:
                    break
            pre[s]=p
        new=safe[:]
        for i,js in enumerate(moves):
            for j in js:
                new[i]&=pre[safe[j]]
                if not new[i]:
                    break
        if new==safe:
            return True,sum(m.bit_count() for m in safe)
        safe=new
    return False,0

def test(B,tr,rel):
    n=len(B); nt=len(tr)
    full=(1<<n)-1; allT=(1<<nt)-1
    nb=[q|1<<v for v,q in enumerate(B)]
    hits=[sum(1<<i for i,t in enumerate(tr) if t>>v&1) for v in range(n)]
    misses={0:allT}
    for size in (1,2,3,4):
        for S in combinations(range(n),size):
            s=sum(1<<v for v in S)
            misses[s]=misses[s^(1<<S[0])]&~hits[S[0]]
    global_dem=set()
    # Any dominating triple wins, and any connected dominating four-set
    # falls under the earlier exclusion. Also a minimal candidate has no fold.
    for size in (3,4):
        for S in combinations(range(n),size):
            s=sum(1<<v for v in S)
            if size==4 and not connected(B,s):
                continue
            if all(any(a>>v&1 for v in S) for a in nb):
                global_dem.add(misses[s])
    for u,v in permutations(range(n),2):
        if not B[u]&~nb[v]:
            global_dem.add(hits[u]&~hits[v])
    with Minisat22() as sl:
        for s in global_dem:
            sl.add_clause([i+1 for i in bits(s)])
        # Subsumption keeps only the smallest witness lists, since all
        # type-presence literals in a witness list are positive.
        def minimal(d):
            acc=[]
            for x in sorted(d,key=int.bit_count):
                if not any((y&x)==y for y in acc):
                    acc.append(x)
            return acc
        for i,t in enumerate(tr):
            both=rel[0][i]|rel[1][i]
            for j in bits(((1<<i)-1)&~both):
                sl.add_clause([-i-1,-j-1])
            demand=set()
            # Neither the representative of t nor a bank vertex may fold
            # into the other. Extra copies of t may witness a distinction.
            for u in range(n):
                if not t&~nb[u]:
                    demand.add(rel[1][i]&~hits[u])
                if not B[u]&~t:
                    demand.add(rel[0][i]&hits[u])
            # Sets consisting of one representative of t and 2 or 3 bank
            # vertices: the remaining witness must miss all of them.
            for sz in (2,3):
                for S in combinations(range(n),sz):
                    s=sum(1<<u for u in S)
                    dom=t
                    for u in S:
                        dom|=nb[u]
                    if dom!=full:
                        continue
                    if sz==3:
                        seen=t&s
                        for _ in range(2):
                            for u in tuple(bits(seen)):
                                seen|=B[u]&s
                        if seen!=s:
                            continue
                    demand.add(rel[0][i]&misses[s])
            for s in minimal(demand):
                if s>>i&1:
                    continue
                sl.add_clause([-i-1]+[j+1 for j in bits(s)])
        if not sl.solve():
            return 0,False,0,False,0
        # SAT support is an upper bound on the possible palette for ANY
        # qualifying realization; a single model is not such an upper bound.
        unknown=allT; supported=0
        while unknown:
            i=(unknown&-unknown).bit_length()-1
            if sl.solve(assumptions=[i+1]):
                model=sum(1<<(x-1) for x in sl.get_model() if 0<x<=nt)
                assert model>>i&1
                supported|=model
                unknown&=~model
            else:
                unknown^=1<<i
        ev,states=gated_game(B,tr,rel[1],supported)
        return supported.bit_count(),ev,states,True,len(global_dem)

atlas=nx.graph_atlas_g()
start=time.monotonic()
tot=Counter()
for ix,ms in cases.items():
    G=atlas[ix]
    priv=sorted(set(range(5))-set(nx.articulation_points(G)))
    pairs=list(combinations(priv,2)); pi={p:i for i,p in enumerate(pairs)}
    maps={tuple(pi[tuple(sorted((a[u],a[v])))] for u,v in pairs)
          for a in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()}
    canonical=[min(sum(1<<a[j] for j in bits(m)) for a in maps)
               for m in range(1<<len(pairs))]
    for m in sorted(ms,key=lambda m:(-m.bit_count(),-m)):
        if time.monotonic()-start>265:
            print("stopped between cases",dict(tot),flush=True)
            raise SystemExit
        allowed={j for j,t in enumerate(canonical) if t in ms
                 and (t.bit_count(),t)<=(m.bit_count(),m)}
        B=[sum(1<<v for v in G[i]) for i in range(5)]+[0]*len(priv)
        for j,d in enumerate(priv):
            edge(B,d,5+j)
        for j,(u,v) in enumerate(combinations(range(5,len(B)),2)):
            if m>>j&1:
                edge(B,u,v)
        tr,rel=mk_palette(B,priv,m,allowed)
        support,ev,states,sat,nd=test(B,tr,rel)
        tot['cases']+=1
        tot['no_support']+=not sat
        tot['no_core_game_evasion']+=sat and not ev
        tot['survivors']+=ev
        print(ix,m,'private-compatible,SAT-supported',len(tr),support,
              'jointly feasible',sat,'abstract evasion,states',ev,states,
              'bank witness lists',nd,flush=True)
print('totals',dict(tot),'seconds',round(time.monotonic()-start,1))
```
