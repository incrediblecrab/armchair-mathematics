```python
import itertools as it
import time
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Glucose3
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import floyd_warshall

# Certify the discarded cases without assuming the conjecture at k=2:
# find a reducing cut AND an actual (5:2)-coloring on its residual.
start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
F = [t for t in it.combinations(range(12),3) if all(e in ix for e in it.combinations(t,2))]
D = nx.Graph()
D.add_nodes_from(range(20))
for a,b in it.combinations(range(20),2):
    e = tuple(sorted(set(F[a]) & set(F[b])))
    if len(e)==2:
        D.add_edge(a,b,cross=ix[e])
slits = []
for a in D:
    dist = nx.single_source_shortest_path_length(D,a)
    b, = [v for v in D if dist[v]==max(dist.values())]
    if a<b:
        slits.extend(sorted(nx.all_shortest_paths(D,a,b)))
perms = sorted(tuple(f[v] for v in range(12))
               for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
p0 = np.array(list(map(int,"332111344344331323434123411142")),dtype=int)
base = np.array(list(map(int,"432434111134112233132212414344")),dtype=int)
profiles = [np.r_[p0,base[[ix[tuple(sorted((f[u],f[v])))] for u,v in E]]] for f in perms]

def girth(u,v,p,g):
    a,b = np.r_[u,u+24,u,u+24],np.r_[v,v+24,v+24,v]
    w = np.r_[2*p,2*p,g-2*p,g-2*p]
    d = floyd_warshall(csr_matrix((w,(a,b)),shape=(48,48)),directed=False)
    return int(np.diag(d[:24,24:]).min())

def cuts(u,v,p,tr):
    U = nx.Graph()
    U.add_nodes_from(range(24))
    U.add_edges_from(zip(u[p==4],v[p==4]))
    if not nx.is_bipartite(U):
        return
    color = nx.bipartite.color(U)
    comp = np.empty(24,dtype=np.uint32)
    for i,c in enumerate(nx.connected_components(U)):
        comp[list(c)]=i
    flips = (2*np.arange(1<<int(comp.max()),dtype=np.uint32))[:,None]
    z = ((flips>>comp)&1).astype(np.int8)^np.array([color[i] for i in range(24)],dtype=np.int8)
    q = p.astype(np.int8)-(z[:,u]^z[:,v])
    a,b,c = (q[:,j] for j in tr.T)
    ok = ((a<=b+c)&(b<=a+c)&(c<=a+b)&(a+b+c<=7)).all(axis=1)
    for i in np.flatnonzero(ok):
        if girth(u,v,q[i],7)>=7:
            yield z[i],q[i]

pairs = [sum(1<<i for i in t) for t in it.combinations(range(5),2)]
bad = [[(i,j) for i,a in enumerate(pairs) for j,b in enumerate(pairs)
        if not l-1<=2-(a&b).bit_count()<=l] for l in range(4)]

def residual_palette(edges,q):
    def var(v,i):
        return 1+10*v+i
    clauses = []
    for v in range(24):
        clauses.append([var(v,i) for i in range(10)])
        clauses.extend([-var(v,i),-var(v,j)] for i,j in it.combinations(range(10),2))
    fixed = False
    for (u,v),l in zip(edges,q.tolist()):
        clauses.extend([-var(u,i),-var(v,j)] for i,j in bad[l])
        if not fixed and l==3:
            clauses.extend(([var(u,pairs.index(3))],[var(v,pairs.index(12))]))
            fixed = True
    with Glucose3(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        pos = set(x for x in solver.get_model() if x>0)
    return [next(pairs[i] for i in range(10) if var(v,i) in pos) for v in range(24)]

stats = Counter()
unresolved = []
example = None
for s,path in enumerate(slits):
    cross = {D[a][b]["cross"] for a,b in zip(path,path[1:])}
    edges = [(u+12*h,v+12*(h^(j in cross))) for h in (0,1) for j,(u,v) in enumerate(E)]
    lookup = {tuple(sorted(e)):i for i,e in enumerate(edges)}
    tr = np.array([[lookup[e] for e in it.combinations(t,2)] for t in it.combinations(range(24),3)
                   if all(e in lookup for e in it.combinations(t,2))])
    u,v = np.array(edges).T
    for i,p in enumerate(profiles):
        if girth(u,v,p,9)!=9:
            continue
        stats["eligible"]+=1
        tried = 0
        for z,q in cuts(u,v,p,tr):
            tried+=1
            pal = residual_palette(edges,q)
            if pal is None:
                continue
            lift = [a|(1<<(5+int(bit))) for a,bit in zip(pal,z)]
            assert all(a<128 and a.bit_count()==3 for a in lift)
            for (x,y),l in zip(edges,p.tolist()):
                r = (lift[x]&lift[y]).bit_count()
                assert 3-r<=l and r<=4-l
            stats["verified (7:3) via cut"]+=1
            stats["needed another cut"]+=int(tried>1)
            if example is None:
                example = (s,i,sum(int(x)<<v for v,x in enumerate(z)),lift)
            break
        else:
            if tried:
                unresolved.append((s,i,tried))
            else:
                stats["cut-irreducible"]+=1
print("counts",dict(stats),"reducibles without integral lift",unresolved,
      "example (slit,symmetry,cut,terminal 7-color sets as bitmasks)",example,
      "seconds",round(time.monotonic()-start,1))
```
