```python
from pathlib import Path
src = r'''
import itertools as it
import numpy as np
import networkx as nx

# Rim 0,...,4; apices 5,6; split vertex 7 on the former spoke 5--0.
E = sorted({tuple(sorted(e)) for e in
            [(i,(i+1)%5) for i in range(5)] +
            [(5,i) for i in range(1,5)] + [(6,i) for i in range(5)] +
            [(7,i) for i in (0,1,4,5)]})
H = nx.Graph(E)
m = len(E)
ei = {e:i for i,e in enumerate(E)}
def edgeid(u,v):
    return ei[tuple(sorted((u,v)))]
def cycles(path):
    u = path[-1]
    if len(path)>=3 and H.has_edge(u,path[0]) and path[1]<u:
        yield tuple(path)
    for v in H[u]:
        if v>path[0] and v not in path:
            yield from cycles(path+[v])
C = sorted(c for u in range(8) for c in cycles([u]))
holes = [c for c in C if H.subgraph(c).number_of_edges()==len(c)]
cuts = np.array([[(s>>u ^ s>>v)&1 for u,v in E] for s in range(128)],dtype=np.int16)
# fe = b*L + A*d. On (1,cut/2) every height is integral.
rows, rhs = [], []
for c in holes:
    ids=[edgeid(u,v) for u,v in zip(c,c[1:]+c[:1])]
    for f in range(1,1<<len(c)):
        if f.bit_count()%2==0:
            continue
        a=[0]*m
        for i,j in enumerate(ids):
            a[j]=1-2*((f>>i)&1)
        rows.append(a)
        rhs.append((f.bit_count()-1)//2)
A=np.array(rows,dtype=np.int16)
b=np.array(rhs,dtype=np.int16)
twice=2*b[:,None]+A@cuts.T
assert np.all(twice%2==0) and twice.min()==0
heights=twice//2
autos=list(nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
def eset(g):
    return tuple(edgeid(g[u],g[v]) for u,v in E)
def mask(indices):
    return sum(1<<int(i) for i in indices)
facets=[mask(np.flatnonzero(row==0)) for row in heights]
ALL=(1<<128)-1
def subfacets(face):
    cand={f&face for f in facets}-{face,0}
    out=[]
    for f in sorted(cand,key=int.bit_count,reverse=True):
        if not any((g&f)==f for g in out):
            out.append(f)
    return out
'''
Path("split_b5_core.py").write_text(src)
exec(src)
from collections import Counter
import shutil, importlib.util
print("core:",E,"planar:",nx.check_planarity(H)[0],"degrees:",sorted(dict(H.degree()).values()))
print("cycles and induced cycles:",sorted(Counter(map(len,C)).items()),sorted(Counter(map(len,holes)).items()))
print("automorphisms:",len(autos),"cut facets:",len(facets),"distinct:",len(set(facets)))
print("facet profiles (number of cuts at successive lattice heights):",
      Counter(tuple(np.bincount(h)) for h in heights))
print("first descent from cut 0:",
      Counter((f.bit_count(),int(heights[i,0])) for i,f in enumerate(facets) if not f&1))
print("available exact polyhedral tools:",
      {s:shutil.which(s) for s in ("normaliz","Normaliz","4ti2-zsolve","polymake","g++")})
print("available Python backends:",
      {s:bool(importlib.util.find_spec(s)) for s in ("PyNormaliz","z3","pysat","ortools","cdd")})
```
