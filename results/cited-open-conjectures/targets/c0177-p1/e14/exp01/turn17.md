```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose3
import time

# Five-rail antichain with all ten letters available inside a block. At
# each interface only the outgoing block must keep D off N[port]. The
# incoming block may put D next to any of its low ports. This is safe
# because the two actual endpoint colours are opposite lows.
t0=time.monotonic()
P=list(permutations(range(5)))
pm=[[sum(((m>>i)&1)<<p[i] for i in range(5)) for m in range(32)] for p in P]
def rename(w,p):
    return tuple(tuple(sorted((p[i],p[j]))) for i,j in w)
words=sorted({min(rename(w,p) for p in P)
              for es in (((0,1),(1,2),(2,3),(3,4),(0,4)),
                         ((0,1),(0,1),(2,3),(2,4),(3,4))) for w in set(permutations(es))})
assert len(words)==22
def block(w):
    g=nx.Graph(); rails=[[] for _ in range(5)]
    for j,(a,b) in enumerate(w):
        g.add_edge(2*j,2*j+1)
        for i,v in ((a,2*j),(b,2*j+1)):
            if rails[i]:g.add_edge(rails[i][-1],v)
            rails[i].append(v)
    return g,[r[0] for r in rails],[r[-1] for r in rails]
def satgraph(g):
    cs=[]
    for i in g:
        vs=[4*i+c+1 for c in range(4)]
        cs.append(vs);cs.extend([-a,-b] for a,b in combinations(vs,2))
        for j,d in nx.single_source_shortest_path_length(g,i,cutoff=3).items():
            if j<i:
                cs.extend([-4*i-c-1,-4*j-c-1] for c,k in enumerate((1,1,2,3)) if d<=k)
    return Glucose3(bootstrap_with=cs)
def relation(w):
    g,f,e=block(w);r=[0]*32
    with satgraph(g) as s:
        for i in e:
            for j in (i,*g[i]):s.add_clause([-(4*j+4)])
        for a in range(16):
            aa=[4*x+1+(1^(a>>i&1)) for i,x in enumerate(f)]
            for b in range(32):
                bb=[4*x+1+(b>>i&1) for i,x in enumerate(e)]
                if s.solve(assumptions=aa+bb):
                    r[a]|=1<<b;r[31^a]|=1<<(31^b)
    return tuple(r)
@lru_cache(None)
def bits(x):
    v=[]
    while x:
        b=x&-x;x-=b;v.append(b.bit_length()-1)
    return tuple(v)
@lru_cache(None)
def prow(x,j):return sum(1<<pm[j][i] for i in bits(x))
def orient(r,j):
    t=[0]*32
    for i,x in enumerate(r):t[pm[j][i]]=prow(x,j)
    return tuple(t)
def action(s,r):
    t=0
    for i in bits(s):t|=r[i]
    return t
def orbit(s):return {prow(s,j) for j in range(120)}
def dom(x,y):return x&y==x
def fixed(rs):
    full=2**32-1
    todo=[(full,())];B={full};seen={full}
    for s,path in todo:
        if s not in B:continue
        for j,r in enumerate(rs):
            t=action(s,r)
            if not t:return None,len(seen),len(path)+1
            O=orbit(t);k=min(O)
            if k in seen:continue
            seen.add(k)
            if any(dom(u,v) for u in B for v in O):continue
            B={u for u in B if not any(dom(v,u) for v in O)}
            B.add(k);todo.append((k,path+(j,)))
    assert all(any(dom(u,v) for u in B for v in orbit(action(s,r))) for s in B for r in rs)
    return sorted(B),len(seen),0
# A nonempty rectangle has independent end constraints, so after a single
# transition a direct range/domain intersection test can certify saturation.
allby={}
for rep in range(1,9):
    rs=[relation(w*rep) for w in words]
    allby[rep]=set(orient(r,j) for r in rs for j in range(120))
    fullrect=sum(len({x for x in r if x})==1 for r in rs)
    B,n,dead=fixed(sorted(allby[rep]))
    sizes=[sum(x.bit_count() for x in r) for r in rs]
    print("repeat",rep,"pairs min/max",(min(sizes),max(sizes)),"rectangles",fullrect,
          "distinct oriented relations",len(allby[rep]),"orbit sets reached",n,
          "minimal live basis",None if B is None else list(map(hex,B)),
          "dead restricted length",dead,flush=True)
for k in (2,3,4):
    R=sorted(set.union(*(allby[i] for i in range(k,2*k))))
    B,n,d=fixed(R)
    print("All blocks with arbitrary repetition >= ",k,": finite generators",len(R),
          "joint fixed basis",None if B is None else list(map(hex,B)),
          "dead restricted length",d)
print("Seconds",round(time.monotonic()-t0,2))
```
