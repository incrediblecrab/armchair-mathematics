```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter
import networkx as nx
import time, random

# Fix only the six joins outside a spanning path. On the other nine joins
# let both high-colour clearances and the low sign adapt to the actual layout.
families=[
 ("IsLR?CDAW",0),("GFwaKK",0),("Gie_pK",0),("M@O??SQHQHOoi?s??",11),
 ("O?LS`?_OIAOD_S?_?_GOB",4),("M_CaZa?_?G`BCGGG_",0),
 ("M]@KP?GC?C_b?W?W_",3),("M]@KOo_?gH?G?B?D_",2),
 ("Mia?__`G_B?RB?B?_",2),("MBZ@KA??_OaB?W?W_",6),("I@OZCMgs?",0),("EFz_",0),
 ("IFGaIQEaO",0),("G@Umf?",0),("IsH@acKBG",0),("MFwaK?@?gH?@?D?P_",0),
 ("Ks??gscIAHHA",0),("O]ooOC@?OG?B?J?C?CGCB",5)]
K=24
contracts=list(product(range(2),range(3),range(4)))
def bits(m):
    while m:
        z=m&-m;m^=z;yield z.bit_length()-1
@lru_cache(None)
def mate(m):return sum(1<<(23-i) for i in bits(m))
supp={(k,c,d):sum(1<<j for j,(l,a,b) in enumerate(contracts)
                   if (k==l or k>=2) and c>=a and d>=b)
      for k,c,d in product(range(4),range(3),range(4))}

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
                result.add(tuple(supp[2 if c>>i&1 else 3 if d>>i&1 else b>>i&1,cc[i],dd[i]] for i in range(3)))
    return result

M=[set() for _ in contracts]
for code,v in families:
    t=profiles(code,v)
    for p in permutations(range(3)):
        mat=[[0]*24 for _ in contracts]
        for row in t:
            l,r,s=(row[j] for j in p)
            for a in bits(s):
                out=mat[a]
                for i in bits(l):out[23-i]|=r
        for a,z in enumerate(mat):M[a].add(tuple(z))
def prune(items):
    out=[]
    for m in sorted(set(items),key=lambda x:(x.bit_count(),x)):
        if not any((t&m)==t for t in out):out.append(m)
    return tuple(out)
def prunemat(mats):
    nums=prune(sum(x<<(24*i) for i,x in enumerate(z)) for z in mats)
    return [tuple((m>>(24*i))&((1<<24)-1) for i in range(24)) for m in nums]
M=list(map(prunemat,M))
@lru_cache(None)
def advance(f,menu):
    inds=tuple(bits(menu))
    out=[]
    for r in M[f]:
        z=0
        for i in inds:z|=r[i]
        if not z:return (0,)
        out.append(z)
    return prune(out)
@lru_cache(maxsize=400000)
def half(word):
    if len(word)==1:return (1<<(23-word[0]),)
    before=half(word[:-1]);f=word[-1]
    if before==(0,):return before
    menus=set()
    for m in before:
        for x in advance(f,m):
            if not x:return (0,)
            menus.add(x)
    return prune(menus)
@lru_cache(maxsize=500000)
def compatible(l,r):
    return min((mate(x)&y).bit_count() for x in l for y in r)

q=nx.petersen_graph()
def pathgen(path):
    if len(path)==10:
        yield path;return
    for v in q[path[-1]]:
        if v not in path:yield from pathgen(path+(v,))
paths={}
for seq in pathgen((0,)):
    chord=tuple((a,b) for a,b in combinations(range(10),2) if b>a+1 and q.has_edge(seq[a],seq[b]))
    rev=tuple(sorted((9-b,9-a) for a,b in chord))
    if rev not in paths:paths.setdefault(chord,seq)
print("Hamilton-path chord patterns",len(paths),list(paths.values()),flush=True)
safe=tuple(i for i in range(24) if any(M[i][0]) and any(M[23-i][0]))
print("individually universally feasible, both endpoints",[(i,contracts[i]) for i in safe],flush=True)

def words(chord,vals):
    u=[[] for _ in range(10)]
    for (a,b),i in zip(chord,vals):u[a].append(i);u[b].append(23-i)
    return tuple(u[0]+[u[i][0] for i in range(1,5)]),tuple(u[9]+[u[i][0] for i in (8,7,6,5)])
def evalword(chord,vals):
    w,z=words(chord,vals)
    l=half(w)
    if l==(0,):return -1
    r=half(z)
    if r==(0,):return -2
    return compatible(l,r)
start=time.monotonic();rng=random.Random(93827);sol=None;counts=Counter()
stages=[tuple(i for i in (5,6,17,18) if i in safe),safe]
for stage,domain in enumerate(stages):
    tries=0
    for chord,seq in paths.items():
        if not stage:
            cases=product(domain,repeat=6)
        else:
            cases=(tuple(rng.choice(domain) for j in range(6)) for _ in range(400000))
        for vals in cases:
            if vals[0]>=12:continue
            n=evalword(chord,vals);counts[stage,n if n<=0 else 1]+=1;tries+=1
            if n>0:
                l,r=words(chord,vals)
                sol=(seq,chord,vals,l,r,len(half(l)),len(half(r)),n)
                break
            if stage and time.monotonic()-start>110:break
        if sol or (stage and time.monotonic()-start>110):break
    print("stage",stage,"tested",tries,"counts",dict(counts),flush=True)
    if sol:break
print("universal adaptive-path certificate on the 18 families",sol,flush=True)
print("message cache",advance.cache_info(),"half cache",half.cache_info(),flush=True)
```
