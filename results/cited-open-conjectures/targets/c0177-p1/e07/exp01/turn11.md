```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter
import random, time
import networkx as nx

# Adaptive witness: reveal fragments in a fixed order. Commit actual port
# states, not clearance splits, only after seeing the current fragment.
families=[
 ("IsLR?CDAW",0),("GFwaKK",0),("Gie_pK",0),("M@O??SQHQHOoi?s??",11),
 ("O?LS`?_OIAOD_S?_?_GOB",4),("M_CaZa?_?G`BCGGG_",0),
 ("M]@KP?GC?C_b?W?W_",3),("M]@KOo_?gH?G?B?D_",2),
 ("Mia?__`G_B?RB?B?_",2),("MBZ@KA??_OaB?W?W_",6),("I@OZCMgs?",0),("EFz_",0),
 ("IFGaIQEaO",0),("G@Umf?",0),("IsH@acKBG",0),("MFwaK?@?gH?@?D?P_",0),
 ("Ks??gscIAHHA",0),("O]ooOC@?OG?B?J?C?CGCB",5)]
states=[(k,c,d) for k,c,d in product(range(4),range(3),range(4))
        if (k==2)==(c==0) and (k==3)==(d==0)]
S=len(states); mask=(1<<S)-1
def bits(m):
    while m:
        z=m&-m;m^=z;yield z.bit_length()-1
compat=[sum(1<<j for j,(l,a,b) in enumerate(states) if l!=k and a+c>=2 and b+d>=3)
        for k,c,d in states]
weak=[sum(1<<j for j,t in enumerate(compat) if not t&~s) for s in compat]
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
                result.add(tuple(states.index((2 if c>>i&1 else 3 if d>>i&1 else b>>i&1,cc[i],dd[i])) for i in range(3)))
    return result
catalog=[]
for f in families:
    tab=profiles(*f)
    catalog.append(set(frozenset(tuple(r[i] for i in p) for r in tab) for p in permutations(range(3))))
def minimal(xs):
    out=[]
    for m in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any((t&m)==t for t in out):out.append(m)
    return tuple(out)
@lru_cache(None)
def box(a,b,c):
    row=sum(c<<(j*S) for j in bits(b))
    return sum(row<<(i*S*S) for i in bits(a))
@lru_cache(None)
def relations(ids,dirs):
    ts=set.union(*(catalog[i] for i in ids))
    axes=[weak if out else compat for out in dirs]
    rr=[]
    for t in ts:
        m=0
        for a,b,c in t:m|=box(axes[0][a],axes[1][b],axes[2][c])
        rr.append(m)
    return minimal(rr)

class Limit(Exception):pass
def game(ids,order,budget=5.0):
    start=time.monotonic()
    q=nx.petersen_graph()
    ix={v:i for i,v in enumerate(order)}
    edges=sorted(tuple(sorted((ix[u],ix[v]))) for u,v in q.edges())[::-1]
    var={e:i for i,e in enumerate(edges)}
    nodes=[(99,()),(99,())]; unique={}
    def node(k,t):
        if all(x==t[0] for x in t):return t[0]
        key=(k,t)
        if key not in unique:
            if len(nodes)>125000 or (len(nodes)%128==0 and time.monotonic()-start>budget):raise Limit
            unique[key]=len(nodes);nodes.append(key)
        return unique[key]
    @lru_cache(maxsize=130000)
    def op(a,b,un):
        if a==b:return a
        if a>b:return op(b,a,un)
        if a==0:return b if un else 0
        if a==1:return 1 if un else b
        i,x=nodes[a];j,y=nodes[b];k=min(i,j)
        if i!=k:x=(a,)*S
        if j!=k:y=(b,)*S
        return node(k,tuple(op(l,r,un) for l,r in zip(x,y)))
    def build(m,vs):
        @lru_cache(None)
        def rec(j,m):
            if not m:return 0
            if j==3:return 1
            n=S**(2-j);small=(1<<n)-1
            return node(vs[j],tuple(rec(j+1,(m>>(n*i))&small) for i in range(S)))
        return rec(0,m)
    win=1; sizes=[]; reason=None
    try:
        for i in reversed(range(10)):
            inc=sorted((var[min(i,ix[u]),max(i,ix[u])],ix[u]>i) for u in q[order[i]])
            vs=tuple(a for a,d in inc);ds=tuple(d for a,d in inc)
            forget=frozenset(k for k,out in inc if out)
            @lru_cache(maxsize=130000)
            def relprod(a,b):
                if not a or not b:return 0
                if a==b==1:return 1
                i,x=nodes[a];j,y=nodes[b];k=min(i,j)
                if i!=k:x=(a,)*S
                if j!=k:y=(b,)*S
                if k in forget:
                    s=0
                    for l,r in set(zip(x,y)):
                        s=op(s,relprod(l,r),True)
                        if s==1:break
                    return s
                return node(k,tuple(relprod(l,r) for l,r in zip(x,y)))
            new=1
            for m in relations(ids,ds):
                new=op(new,relprod(win,build(m,vs)),False)
                if new==0:break
            win=new; sizes.append(len(nodes))
            relprod.cache_clear()
            if win==0:break
            if time.monotonic()-start>budget:raise Limit
        return ("WIN" if win==1 and len(sizes)==10 else "LOSE",len(sizes),len(nodes))
    except Limit:
        return ("LIMIT",len(sizes),len(nodes))
    finally:op.cache_clear()

q=nx.petersen_graph()
rng=random.Random(2861)
orders=[tuple(range(10)),(0,1,2,3,4,9,6,8,5,7),(0,1,4,5,2,6,3,8,7,9)]
# Prefix orbits reduce repeated search over vertex orders. Prioritize low
# frontier width, but vary the number of already-revealed neighbours.
seen=set(); pool=[]
for a in range(7500):
    perm=tuple(rng.sample(range(10),10)); seq=[]; used=set()
    for v in perm:
        seq.append(tuple(j for j,u in enumerate(perm[:len(used)]) if q.has_edge(u,v)));used.add(v)
    shape=tuple(seq)
    if shape in seen:continue
    seen.add(shape)
    cuts=[sum(q.has_edge(x,y) for x in perm[:j] for y in perm[j:]) for j in range(1,10)]
    pool.append((max(cuts),sum(cuts),rng.random(),perm))
pool.sort()
orders.extend(x[-1] for x in pool[:70])
orders.extend(x[-1] for x in rng.sample(pool,min(120,len(pool))))
for ids,seconds in [((1,),18),((1,10,0),23),((1,17,12),23),
                    ((1,10,0,17,12,15,13),52),(tuple(range(18)),100)]:
    started=time.monotonic();counts=Counter();best=0
    for order in orders:
        r,n,m=game(ids,order,4.0)
        counts[r]+=1
        if r=="LOSE":best=max(best,n)
        if r=="WIN":
            print("universal adaptive actual-state strategy",ids,"order",order,"MDD nodes",m,flush=True)
            break
        if time.monotonic()-started>seconds:break
    print("families",ids,"distinct tested order outcomes",dict(counts),
          "latest backward step reached by a losing strategy",best,flush=True)
```
