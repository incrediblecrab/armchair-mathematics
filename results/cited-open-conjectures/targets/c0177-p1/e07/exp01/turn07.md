```python
from itertools import product, permutations, combinations
from functools import lru_cache
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Reverse the earlier split: fix rim contracts but let the spoke joining
# each pair of fragments adapt to *both* fragments and their orientations.
families=[
 ("IsLR?CDAW",0),("GFwaKK",0),("Gie_pK",0),("M@O??SQHQHOoi?s??",11),
 ("O?LS`?_OIAOD_S?_?_GOB",4),("M_CaZa?_?G`BCGGG_",0),
 ("M]@KP?GC?C_b?W?W_",3),("M]@KOo_?gH?G?B?D_",2),
 ("Mia?__`G_B?RB?B?_",2),("MBZ@KA??_OaB?W?W_",6),("I@OZCMgs?",0),("EFz_",0),
 ("IFGaIQEaO",0),("G@Umf?",0),("IsH@acKBG",0),("MFwaK?@?gH?@?D?P_",0),
 ("Ks??gscIAHHA",0),("O]ooOC@?OG?B?J?C?CGCB",5)]
K=24
contracts=list(product(range(2),range(3),range(4)))
full=(1<<24)-1
sid={(k,c,d):sum(1<<j for j,(l,a,b) in enumerate(contracts)
                  if (k==l or k>=2) and c>=a and d>=b)
     for k,c,d in product(range(4),range(3),range(4))}
def bits(m):
    while m:
        z=m&-m;m^=z;yield z.bit_length()-1
@lru_cache(None)
def mate(m):return sum(1<<(23-i) for i in bits(m))
def profiles(code,v):
    g=nx.from_graph6_bytes(code.encode()); order=sorted(g[v]);g.remove_node(v)
    assert nx.is_connected(g) and not any(g.has_edge(i,j) for i,j in combinations(order,2))
    order+=sorted(set(g)-set(order));n=len(order);fullv=(1<<n)-1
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
    ds=[(m,depths(m,3)) for m in packs(fullv,3)]
    result=set()
    for c in packs(fullv,2):
        cc=depths(c,2)
        for d,dd in ds:
            if c&d:continue
            for b in bp(fullv^c^d):
                result.add(tuple(sid[2 if c>>i&1 else 3 if d>>i&1 else b>>i&1,cc[i],dd[i]] for i in range(3)))
    return result

def antichain(masks):
    out=[]
    for m in sorted(set(masks),key=int.bit_count):
        if not any((t&m)==t for t in out):out.append(m)
    return tuple(sorted(out))
def relations(t):
    for p in permutations(range(3)):
        a=[0]*576
        for row in t:
            left,right,spoke=(row[j] for j in p)
            for x in bits(mate(left)):
                for y in bits(right):a[24*x+y]|=spoke
        yield tuple(a)
catalog=[list(relations(profiles(*f))) for f in families]

def paired_test(catalog):
    oriented=list(set(m for orb in catalog for m in orb))
    ch=[antichain(m[i] for m in oriented) for i in range(576)]
    types=sorted(set(ch)-{(0,)})
    def compatible(t,u):return all(mate(x)&y for x in t for y in u)
    comp={t:{u for u in types if compatible(t,u)} for t in types}
    live=[i for i in range(576) if ch[i]!=(0,) and comp[ch[i]]]
    alive={ch[i] for i in live}
    print("oriented tables",len(oriented),"locally universal rim pairs",sum(x!=(0,) for x in ch),
          "spoke-compatible rim pairs",len(live),"menu types",len(alive),flush=True)
    if not live:return
    q=nx.petersen_graph()
    nxt={i:(i+1)%5 for i in range(5)}
    nxt.update({5+i:5+(i+2)%5 for i in range(5)})
    prev={u:v for v,u in nxt.items()}
    pool=IDPool()
    with Solver(name="g4") as s:
        for i in range(10):
            s.append_formula(CardEnc.equals([pool.id(("e",i,x)) for x in range(K)],1,vpool=pool,
                                            encoding=EncType.seqcounter).clauses)
            s.add_clause([pool.id(("r",i,j)) for j in live])
            for j in live:
                r=pool.id(("r",i,j))
                s.add_clause([-r,pool.id(("e",prev[i],j//K))])
                s.add_clause([-r,pool.id(("e",i,j%K))])
                s.add_clause([-r,pool.id(("t",i,ch[j]))])
        for i in range(5):
            for x in alive:
                for y in alive-comp[x]:
                    s.add_clause([-pool.id(("t",i,x)),-pool.id(("t",5+i,y))])
        if not s.solve():
            print("no layout-independent rim template; not graph UNSAT",flush=True)
            return
        model=set(s.get_model())
        e=[next(x for x in range(K) if pool.id(("e",i,x)) in model) for i in range(10)]
        j=[K*e[prev[i]]+e[i] for i in range(10)]
        print("universal adaptive-matching certificate",e,"worst numbers of compatible spoke contracts",
              [min((mate(x)&y).bit_count() for x in ch[j[i]] for y in ch[j[5+i]]) for i in range(5)],
              flush=True)
for n in (2,12,len(families)):
    print("first",n,"families",flush=True)
    paired_test(catalog[:n])

# Independently solve the actual 10-fragment layout assembled from the two
# failed 16-census pentagon words. Codes use incoming, outgoing, spoke ports.
outer=[(15,"120"),(1,"120"),(1,"210"),(15,"210"),(16,"012")]
inner=[(17,"012"),(17,"012"),(11,"120"),(17,"012"),(17,"012")]
def expand(outer,inner):
    big=nx.Graph();p={}; offset=0
    for ring,word in enumerate((outer,inner)):
        for t,(fi,perm) in enumerate(word):
            i=(t if ring==0 else 5+2*t%5)
            code,v=families[fi];g=nx.from_graph6_bytes(code.encode())
            ports=sorted(g[v]);g.remove_node(v); order=ports+sorted(set(g)-set(ports))
            mp={u:offset+j for j,u in enumerate(order)}
            big.add_edges_from((mp[x],mp[y]) for x,y in g.edges())
            p[i]=tuple(offset+int(k) for k in perm);offset+=len(g)
        for t in range(5):
            i=t if not ring else 5+2*t%5
            j=(t+1)%5 if not ring else 5+2*(t+1)%5
            big.add_edge(p[i][1],p[j][0])
    for i in range(5):big.add_edge(p[i][2],p[5+i][2])
    return big
def direct(g):
    r=(1,1,2,3)
    ds=list(nx.all_pairs_shortest_path_length(g,cutoff=3))
    v=lambda i,k:1+4*i+k
    with Solver(name="g4") as s:
        for i,d in ds:
            s.add_clause([v(i,k) for k in range(4)])
            for a,b in combinations(range(4),2):s.add_clause([-v(i,a),-v(i,b)])
            for j,dist in d.items():
                if i<j:
                    for k in range(4):
                        if dist<=r[k]:s.add_clause([-v(i,k),-v(j,k)])
        if not s.solve():return None
        m=set(s.get_model())
        w=''.join(next("ABCD"[k] for k in range(4) if v(i,k) in m) for i in range(len(g)))
    assert all(w[i]!=w[j] or d>r["ABCD".index(w[i])] for i,di in ds for j,d in di.items() if i<j)
    return w
g=expand(outer,inner)
assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
print("paired failed words: order, edges, direct full-distance witness",len(g),len(g.edges()),direct(g))
```
