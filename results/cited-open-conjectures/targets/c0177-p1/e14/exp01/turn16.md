```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter
import time
import networkx as nx
from pysat.solvers import Glucose3

# Search the five-rail antichain at round boundaries. Inside a round
# all ten letter transitions are unrestricted. Between rounds require
# low opposite endpoint colours and no D in the two cut neighbourhoods.
# This is a sufficient certificate only; a dead restricted row is not
# an uncolourable graph.
start=time.monotonic()
pairs=list(combinations(range(5),2))
P=list(permutations(range(5)))
def relabel(w,p):
    return tuple(tuple(sorted((p[i],p[j]))) for i,j in w)
def canon(w):
    return min(relabel(w,p) for p in P)
def block(w):
    g=nx.Graph()
    rails=[[] for _ in range(5)]
    for j,(a,b) in enumerate(w):
        x,y=2*j,2*j+1
        g.add_edge(x,y)
        for i,v in ((a,x),(b,y)):
            if rails[i]:g.add_edge(rails[i][-1],v)
            rails[i].append(v)
    assert all(rails)
    return g,[r[0] for r in rails],[r[-1] for r in rails]
def solver(g):
    clauses=[]
    for i in g:
        vs=[4*i+c+1 for c in range(4)]
        clauses.append(vs)
        clauses.extend([-a,-b] for a,b in combinations(vs,2))
        for j,d in nx.single_source_shortest_path_length(g,i,cutoff=3).items():
            if j<i:
                for c,k in enumerate((1,1,2,3)):
                    if d<=k:clauses.append([-4*i-c-1,-4*j-c-1])
    return Glucose3(bootstrap_with=clauses)
def relation(w):
    g,first,last=block(w)
    r=[0]*32
    with solver(g) as s:
        for i in set(first+last):
            for j in (i,*g[i]):s.add_clause([-(4*j+4)])
        for a in range(16):
            aa=[4*x+1+(1^(a>>i&1)) for i,x in enumerate(first)]
            for b in range(32):
                bb=[4*x+1+(b>>i&1) for i,x in enumerate(last)]
                if s.solve(assumptions=aa+bb):
                    r[a]|=1<<b
                    r[31^a]|=1<<(31^b)
    return tuple(r)
pm=[[sum(((m>>i)&1)<<p[i] for i in range(5)) for m in range(32)] for p in P]
@lru_cache(None)
def bits(x):
    a=[]
    while x:
        b=x&-x;x-=b;a.append(b.bit_length()-1)
    return tuple(a)
@lru_cache(None)
def permrow(x,j):
    return sum(1<<pm[j][b] for b in bits(x))
def pmrel(r,j):
    t=[0]*32
    for i,x in enumerate(r):t[pm[j][i]]=permrow(x,j)
    return tuple(t)
def image(s,r):
    t=0
    for j in bits(s):t|=r[j]
    return t
def canonical(s):
    return min(permrow(s,j) for j in range(120))
def sat(rs):
    # All port conjugates are letters of this round automaton. Test
    # every transition of each minimal reachable boundary-colour set.
    layers=[(2**32-1,())]; basis={2**32-1}
    visited={2**32-1};n=0;deep=0
    for s,path in layers:
        if s not in basis:continue
        n+=1; deep=max(deep,len(path))
        for j,r in enumerate(rs):
            u=image(s,r)
            if not u:return False,n,deep,path+(j,),[]
            k=canonical(u)
            if k in visited:continue
            visited.add(k)
            orb={permrow(u,h) for h in range(120)}
            if any((v&t)==v for v in basis for t in orb):continue
            basis={v for v in basis if not any((t&v)==t for t in orb)}
            basis.add(k)
            # Keep physical state to reconstruct actual words on failure.
            layers.append((k,path+(j,)))
    return True,n,deep,(),sorted(basis)
# All five-rung rounds whose rail-use multigraph is a pentagon or a
# doubled pair plus a triangle. Every rail is touched exactly twice.
C=[(0,1),(1,2),(2,3),(3,4),(0,4)]
H=[(0,1),(0,1),(2,3),(2,4),(3,4)]
words=sorted({canon(w) for es in (C,H) for w in permutations(es)})
print("Round representatives modulo rail permutation:",len(words))
all_sets=[]
for rep in (1,2,3):
    allrels={}
    individual=Counter()
    for i,w in enumerate(words):
        r=relation(w*rep)
        rs=sorted({pmrel(r,j) for j in range(120)})
        for t in rs:allrels[t]=i
        ok,n,d,path,B=sat(rs)
        individual[ok]+=1
        print("repeat",rep,"type",i,"word",".".join(f"{a}{b}" for a,b in w),
              "low-cut pairs",sum(x.bit_count() for x in r),
              "oriented matrices",len(rs),"nonempty for arbitrary concatenations",ok,
              "minimal set masses",sorted({x.bit_count() for x in B}),
              "dead restricted length",len(path))
    all_sets.append(allrels)
    rs=list(allrels)
    ok,n,d,path,B=sat(rs)
    print("UNION repeat",rep,"distinct relations",len(rs),"individually live",dict(individual),
          "jointly live",ok,"expanded",n,"depth",d,"basis",list(map(hex,B)),
          "dead restricted length",len(path),flush=True)
print("Seconds",round(time.monotonic()-start,2))
```
