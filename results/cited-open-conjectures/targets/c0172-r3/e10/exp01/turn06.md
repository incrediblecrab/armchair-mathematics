```python
from itertools import product, combinations
from collections import Counter
from math import perm
import networkx as nx
from pysat.solvers import Minisat22

# A triangulated octagon with three consecutive ears whose ONLY rim
# neighbor is vertex 8. This allows a separate check of the bottleneck
# at one shared supplier, without imposing any core-color validity.
core = [set() for _ in range(8)]
def join(N,u,v):
    assert u!=v
    N[u].add(v)
    N[v].add(u)
for j in range(8):
    join(core,j,(j+1)%8)
for j in (0,2,4,6):
    join(core,j,(j+2)%8)
join(core,0,4)

def graph(lens):
    r=sum(lens)
    N=[s.copy() for s in core]+[set() for _ in range(r)]
    p=0
    for i in range(6): join(N,8,i)
    for h,L in zip((6,7,0),lens):
        for d in range(L+1): join(N,h,8+(p+d)%r)
        for d in range(L): join(N,8+(p+d)%r,8+(p+d+1)%r)
        p+=L
    assert all(N[i]=={i-1,i+1,8} for i in (1,3,5))
    G=nx.Graph()
    G.add_edges_from((v,w) for v,ns in enumerate(N) for w in ns)
    G.add_edges_from((8+r,8+i) for i in range(r))
    assert nx.check_planarity(G)[0] and len(G.edges)==3*len(G)-6
    return N

def assignments(t=()):
    if len(t)==8:
        ns=[len({t[w] for w in s}) for s in core]
        valid=all(k>=min(3,len(s)) for k,s in zip(ns,core))
        h=t[::2]
        guard=all(a!=b for a,b in zip(h,h[1:])) and len(set(h))<=3
        yield t,perm(4,1+max(t)),valid,guard
    else:
        for x in range(min(4,max(t,default=-1)+2)):
            yield from assignments(t+(x,))
cores=list(assignments())
X=lambda i,k: 1+4*i+k
def cnf(N):
    for i,s in enumerate(N):
        yield [X(i,k) for k in range(4)]
        for a,b in combinations(range(4),2): yield [-X(i,a),-X(i,b)]
        for pair in combinations(range(4),2):
            yield [X(w,k) for w in s for k in range(4) if k not in pair]
def deficit(N,c):
    return sum(max(0,min(3,len(s))-len({c[w] for w in s})) for s in N)

# Keep all run lengths positive and the order >=19. Vary their residues
# and include some runs longer than the point of fan-table stabilization.
hist=Counter()
representatives={}
samples={}
for lens in product(range(1,7),repeat=3):
    if sum(lens) not in (11,12,15,18): continue
    N=graph(lens)
    H=Counter()
    with Minisat22(bootstrap_with=list(cnf(N))) as sat:
        for t,wt,v,g in cores:
            if not g and lens!=(4,3,4):
                ok=False  # provable directly at ears 1,3,5
            else:
                ok=sat.solve(assumptions=[X(i,k) for i,k in enumerate(t)])
            if ok:
                model=set(sat.get_model())
                c=tuple(next(k for k in range(4) if X(i,k) in model) for i in range(len(N)))
                assert c[:8]==t and deficit(N,c)==0 and g
                if lens==(4,3,4): samples.setdefault(("witness",v),"".join(map(str,c)))
            elif lens==(4,3,4):
                samples.setdefault(("nonextending",v,g),"".join(map(str,t)))
            H[v,g,ok]+=wt
    assert sum(H.values())==4**8
    key=tuple(sorted(H.items()))
    hist[key]+=1
    representatives.setdefault(key,lens)
print("core map orbits",len(cores),"collars",sum(hist.values()),"different censuses",len(hist))
print("census keys: (valid on core, passes shared-ear guard, extends unrestricted on rim)")
for key,n in sorted(hist.items(),key=lambda x:-x[1])[:12]:
    print(n,"collars; example lengths",representatives[key],key)
print("samples at (4,3,4):",samples)
```
