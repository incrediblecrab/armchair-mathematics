```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# First ask whether a single set of edge contracts covers all mixtures.
# A contract (low,c,d) allows its low colour or either high colour, subject
# to the two clearance lower bounds. Its mate is (1-low,2-c,3-d).
reps = [
    ("IsLR?CDAW",0), ("GFwaKK",0), ("Gie_pK",0),
    ("M@O??SQHQHOoi?s??",11), ("O?LS`?_OIAOD_S?_?_GOB",4),
    ("M_CaZa?_?G`BCGGG_",0), ("M]@KP?GC?C_b?W?W_",3),
    ("M]@KOo_?gH?G?B?D_",2), ("Mia?__`G_B?RB?B?_",2),
    ("MBZ@KA??_OaB?W?W_",6), ("I@OZCMgs?",0),
    (nx.to_graph6_bytes(nx.petersen_graph(),header=False).strip().decode(),0),
    (nx.to_graph6_bytes(nx.complete_bipartite_graph(3,3),header=False).strip().decode(),0),
]
perms=list(permutations(range(3)))
contracts=list(product(range(2),range(3),range(4)))
mate=[contracts.index((1-l,2-c,3-d)) for l,c,d in contracts]
K=len(contracts)
states=[(k,c,d) for k,c,d in product(range(4),range(3),range(4))
        if (k==2)==(c==0) and (k==3)==(d==0)]
support={s:tuple(i for i,(l,c,d) in enumerate(contracts)
                 if (s[0]>=2 or s[0]==l) and s[1]>=c and s[2]>=d) for s in states}
@lru_cache(None)
def box(t):
    x,y,z=t
    piece=sum(1<<j for j in support[z])
    row=sum(piece<<(j*K) for j in support[y])
    return sum(row<<(i*K*K) for i in support[x])

def tabulate(code,v):
    g=nx.from_graph6_bytes(code.encode()); ports=sorted(g[v]); g.remove_node(v)
    assert nx.is_connected(g) and not any(g.has_edge(i,j) for i,j in combinations(ports,2))
    order=ports+sorted(set(g)-set(ports)); n=len(order); full=(1<<n)-1
    dist=dict(nx.all_pairs_shortest_path_length(g))
    balls=[[sum(1<<j for j,y in enumerate(order) if dist[x][y]<=r) for x in order] for r in range(4)]
    adj=[m^(1<<i) for i,m in enumerate(balls[1])]
    def packs(av,r,u=0):
        yield u
        while av:
            b=av&-av; av^=b
            yield from packs(av&~balls[r][b.bit_length()-1],r,u|b)
    @lru_cache(None)
    def bp(rem):
        possible={0}
        while rem:
            level=rem&-rem; side=0; signs=[0,0]
            while level:
                rem^=level; signs[side]|=level; z=0
                while level:
                    b=level&-level;level^=b;z|=adj[b.bit_length()-1]
                if z&signs[side]:return ()
                side^=1;level=z&rem
            possible={m|(s&7) for m in possible for s in signs}
        return tuple(possible)
    def depths(high,r):
        return tuple(next((j for j in range(r) if high&balls[j][i]),r) for i in range(3))
    ds=[(m,depths(m,3)) for m in packs(full,3)]
    result=set()
    for c in packs(full,2):
        cc=depths(c,2)
        for d,dd in ds:
            if c&d:continue
            for b in bp(full^c^d):
                result.add(tuple((2 if c>>i&1 else 3 if d>>i&1 else b>>i&1,cc[i],dd[i]) for i in range(3)))
    return result

ALL=(1<<(K**3))-1
local=[]
for code,v in dict.fromkeys(reps):
    t=tabulate(code,v)
    orb=[]
    for p in perms:
        s=0
        for row in t:s|=box(tuple(row[i] for i in p))
        orb.append(s)
    common=ALL
    for s in orb:common&=s
    local.append((code,v,common,orb))
    print("base/root",code,v,"exact triples",len(t),"contracts valid in every orientation",common.bit_count(),flush=True)

q=nx.petersen_graph()
inc=[sorted(q[i]) for i in range(10)]
def search(relations):
    pool=IDPool()
    ed={tuple(sorted(e)):i for i,e in enumerate(q.edges())}
    def literal(v,u,a):
        return pool.id((ed[min(v,u),max(v,u)],a if v<u else mate[a]))
    with Solver(name="g4") as solver:
        for i in range(15):
            lits=[pool.id((i,a)) for a in range(K)]
            solver.append_formula(CardEnc.equals(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses)
        for v,rel in enumerate(relations):
            neg=[[ -literal(v,u,a) for a in range(K)] for u in inc[v]]
            bits=rel.to_bytes((K**3+7)//8,"little")
            for x,y,z in product(range(K),repeat=3):
                j=(x*K+y)*K+z
                if not bits[j>>3]>>(j&7)&1:
                    solver.add_clause([neg[0][x],neg[1][y],neg[2][z]])
        if not solver.solve():return None
        model=set(solver.get_model())
        chosen=[tuple(next(a for a in range(K) if literal(v,u,a) in model) for u in inc[v]) for v in range(10)]
        assert all(rel>>((x*K+y)*K+z)&1 for rel,(x,y,z) in zip(relations,chosen))
        assert all(mate[chosen[v][inc[v].index(u)]]==chosen[u][inc[u].index(v)] for v,u in q.edges())
        return chosen
allrel=ALL
for _,_,s,_ in local:allrel&=s
print("common universal contracts",allrel.bit_count(),flush=True)
signs=Counter()
for x,y,z in product(range(K),repeat=3):
    if allrel>>((x*K+y)*K+z)&1:
        signs[tuple(contracts[i][0] for i in (x,y,z))]+=1
print("common by low signs",sorted(signs.items()),flush=True)
w=search([allrel]*10) if allrel else None
print("universal edge contract layout",w,flush=True)
if w is None:
    # Find a small set of fragment families sufficient to defeat *uniform*
    # contracts. This does not certify any graph uncolourable.
    active=list(range(len(local)))
    for i in reversed(active[:]):
        rel=ALL
        for j in active:
            if i!=j:rel&=local[j][2]
        if not rel or search([rel]*10) is None:active.remove(i)
    print("minimal incompatible uniform-contract families",[(local[i][0],local[i][1]) for i in active])
```
