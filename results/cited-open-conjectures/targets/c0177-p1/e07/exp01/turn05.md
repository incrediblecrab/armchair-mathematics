```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter
import networkx as nx
import time

# Leave all ten rim edges adaptive. A fixed contract on each of the five
# spokes separates the Petersen quotient into two independent 5-cycles.
reps = [
    ("IsLR?CDAW",0), ("GFwaKK",0), ("Gie_pK",0),
    ("M@O??SQHQHOoi?s??",11), ("O?LS`?_OIAOD_S?_?_GOB",4),
    ("M_CaZa?_?G`BCGGG_",0), ("M]@KP?GC?C_b?W?W_",3),
    ("M]@KOo_?gH?G?B?D_",2), ("Mia?__`G_B?RB?B?_",2),
    ("MBZ@KA??_OaB?W?W_",6), ("I@OZCMgs?",0), ("EFz_",0)
]
perms=list(permutations(range(3)))
K=24
contracts=list(product(range(2),range(3),range(4)))
mate=[contracts.index((1-l,2-c,3-d)) for l,c,d in contracts]
sid={(k,c,d): tuple(i for i,(l,a,b) in enumerate(contracts)
                      if (k==l or k>=2) and c>=a and d>=b)
     for k,c,d in product(range(4),range(3),range(4))}
def tabulate(code,v):
    g=nx.from_graph6_bytes(code.encode()); order=sorted(g[v]); g.remove_node(v)
    assert nx.is_connected(g) and not any(g.has_edge(i,j) for i,j in combinations(order,2))
    order+=sorted(set(g)-set(order)); n=len(order); full=(1<<n)-1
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
                while level:
                    b=level&-level;level^=b;z|=adj[b.bit_length()-1]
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

mask=(1<<K)-1
@lru_cache(None)
def rimbox(x,y):
    # Row index is the contract on the previous outgoing rim edge.
    col=sum(1<<j for j in sid[y])
    return sum(col<<(K*mate[i]) for i in sid[x])
raw=[{} for _ in contracts]
for ri,(code,v) in enumerate(reps):
    t=tabulate(code,v)
    for pi,(a,b,c) in enumerate(perms):
        mats=[0]*K
        for row in t:
            box=rimbox(row[a],row[b])
            for i in sid[row[c]]:mats[i]|=box
        for i,m in enumerate(mats):raw[i].setdefault(m,(ri,pi))
def minimal(seq):
    keep=[]
    for m in sorted(set(seq),key=lambda x:(x.bit_count(),x)):
        if not any((t&m)==t for t in keep):keep.append(m)
    return tuple(keep)
one=[minimal(t) for t in raw]

@lru_cache(maxsize=60000)
def rows(m):
    return tuple((m>>(K*i))&mask for i in range(K))
@lru_cache(maxsize=150000)
def rowmul(r,b):
    s=0;v=rows(b)
    while r:
        z=r&-r;r^=z;s|=v[z.bit_length()-1]
    return s
@lru_cache(maxsize=150000)
def mul(a,b):
    return sum(rowmul(r,b)<<(K*i) for i,r in enumerate(rows(a)))
@lru_cache(maxsize=20000)
def transpose(b):
    ans=0
    for i,r in enumerate(rows(b)):
        while r:
            z=r&-r;r^=z;ans|=1<<(K*(z.bit_length()-1)+i)
    return ans
@lru_cache(None)
def pair(a,b):
    return minimal(mul(x,y) for x in one[a] for y in one[b])
@lru_cache(None)
def three(a,b,c):
    return minimal(mul(x,y) for x in pair(a,b) for y in one[c])
def canon(w):
    w=tuple(w); opts=[]
    for s in (w,w[::-1],tuple((a+12)%24 for a in w),tuple((a+12)%24 for a in w[::-1])):
        for j in range(5):opts.append(s[j:]+s[:j])
    return min(opts)
@lru_cache(None)
def cycle(w):
    a,b,c,d,e=w
    p=pair(a,b); t=three(c,d,e)
    return all(x & y for x in p for y in map(transpose,t))
def both(w):
    f=canon(w);g=canon(tuple(mate[w[i]] for i in (0,2,4,1,3)))
    return cycle(f) and cycle(g)
print("contract=(allowed low, C bound, D bound); minimal single-vertex rim relations",flush=True)
for i in range(12):
    print(contracts[i],len(one[i]),"minimal two-vertex products",len(pair(i,i)),flush=True)
print("constant spokes: contract, outer all-layouts, inner all-layouts",flush=True)
sol=None
for i in range(12):
    a=cycle(canon((i,)*5)); b=cycle(canon((mate[i],)*5))
    print(contracts[i],a,b,flush=True)
    if a and b and sol is None:sol=(i,)*5
print("starting two-contract spoke words",flush=True)
attempts=Counter()
start=time.monotonic()
stop=False
if sol is None:
    for i in sorted(range(12),key=lambda i:(not cycle(canon((i,)*5)),i)):
        if stop:break
        for j in range(24):
            if i==j:continue
            for pattern in ((i,i,i,i,j),(i,i,i,j,j),(i,i,j,i,j)):
                attempts["tested"]+=1
                if both(pattern):
                    sol=pattern;stop=True;break
                if time.monotonic()-start>165:
                    stop=True;break
            if stop:break
print("two-contract words attempted",attempts["tested"],"distinct pentagon tests",cycle.cache_info(),flush=True)
print("universal adaptive-spoke certificate for these families",
      None if sol is None else [contracts[i] for i in sol],flush=True)
if sol is not None:
    for w in (tuple(sol),tuple(mate[sol[i]] for i in (0,2,4,1,3))):
        a,b,c,d,e=w
        p,t=pair(a,b),three(c,d,e)
        print("cycle",w,"minimal left/right products",len(p),len(t),
              "minimum compatible boundary pairs",min((x&transpose(y)).bit_count() for x in p for y in t))
else:
    # A failed template does not make an expanded graph uncolourable.
    for i in (0,5,6,9,10,11):
        bad=next(((x,y) for x in pair(i,i) for y in three(i,i,i) if not x&transpose(y)),None)
        if bad:
            x,y=bad
            word2=next((a,b) for a in one[i] for b in one[i] if mul(a,b)==x)
            uv,c=next((uv,c) for uv in pair(i,i) for c in one[i] if mul(uv,c)==y)
            word3=next((a,b,c) for a in one[i] for b in one[i] if mul(a,b)==uv)
            print("fixed-contract failure only",contracts[i],"root/permutation IDs",
                  [raw[i][m] for m in word2+word3],flush=True)
```
