```python
from collections import Counter
from itertools import combinations, permutations, product
import networkx as nx
import numpy as np

# Independent annulus enumeration: cap both rims of each possible cross-edge set.
# A capped annulus is a simple triangulation on 10 vertices, hence has 24 edges:
# 8 rim edges, 8 cap edges, and exactly 8 cross edges.
D = [tuple((a+s*i)%4 for i in range(4)) for a in range(4) for s in (1,-1)]
maps = [p+tuple(4+j for j in q) for p,q in product(D,repeat=2)]
def key(faces):
    return tuple(sorted(tuple(sorted(f)) for f in faces))
def move(F,p):
    return key(tuple(p[x] for x in f) for f in F)

base = nx.Graph()
for i in range(4):
    j=(i+1)%4
    base.add_edges_from([(i,j),(i+4,j+4),(8,i),(9,i+4)])
cross = list(product(range(4),range(4,8)))
labeled=set()
for X in combinations(cross,8):
    if len(set(x for e in X for x in e)) != 8:
        continue
    G=base.copy()
    G.add_edges_from(X)
    planar,emb=nx.check_planarity(G)
    if not planar:
        continue
    visited=set()
    faces=[]
    for u,v in emb.edges():
        if (u,v) not in visited:
            f=emb.traverse_face(u,v,visited)
            assert len(f)==3
            if max(f)<8:
                faces.append(f)
    F=key(faces)
    assert len(F)==8 and all(0<sum(x<4 for x in f)<3 for f in F)
    assert F not in labeled
    labeled.add(F)

cores=sorted({min(move(F,p) for p in maps) for F in labeled})
marked=[]
for F in cores:
    acts=[tuple(F.index(tuple(sorted(p[x] for x in f))) for f in F)
          for p in maps if move(F,p)==F]
    marked.append(len({min(sum(1<<a[k] for k in range(8) if mask>>k&1)
                           for a in acts) for mask in range(256)}))
print("Independent cap enumeration: labeled (both relative orientations), cores, marked orbits:",
      len(labeled),len(cores),marked)
assert len(cores)==7 and sum(marked)==1063

# Realize the first minimum from the transfer run, then forget profiles entirely.
F=cores[0]
seed=((0,1,3),(1,2,3))
bounded=[]
centers=[]
for k,(a,b,c) in enumerate(seed+F):
    if k<2 or (240>>(k-2))&1:
        x=8+len(centers)
        centers.append((x,(a,b,c)))
        bounded.extend([(a,b,x),(b,c,x),(c,a,x)])
    else:
        bounded.append((a,b,c))
n=8+len(centers)
adj=[set() for _ in range(n)]
edges=Counter()
for f in bounded:
    for a,b in combinations(f,2):
        adj[a].add(b); adj[b].add(a)
        edges[tuple(sorted((a,b)))]+=1
assert set(e for e,m in edges.items() if m==1)=={(4,5),(5,6),(6,7),(4,7)}
assert all(m in (1,2) for m in edges.values()) and len(edges)==3*n-7
print("Annulus faces in mask order:",F)
print("Actual centers and their triples:",centers,"n, edges, bounded faces:",n,len(edges),len(bounded))

# The degree-three center on 013 forces distinctly colored corners there.
# Pin them to 0,1,2; enumerate every assignment on the other 11 vertices.
pin={0:0,1:1,3:2}
free=[i for i in range(n) if i not in pin]
N=4**len(free)
bitsize=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
hist=np.zeros(256,dtype=np.int64)
for start in range(0,N,65536):
    k=np.arange(start,min(start+65536,N),dtype=np.uint32)
    col=np.empty((n,len(k)),dtype=np.uint8)
    for i,c in pin.items():
        col[i]=c
    for j,i in enumerate(free):
        col[i]=(k>>(2*j))&3
    cbits=np.uint8(1)<<col
    good=np.ones(len(k),dtype=bool)
    for nb in adj:
        seen=np.bitwise_or.reduce(cbits[sorted(nb)],axis=0)
        good &= bitsize[seen]>=min(len(nb),3)
    h=sum(col[i+4].astype(np.uint16)<<(2*i) for i in range(4))
    hist+=np.bincount(h[good],minlength=256)
full=Counter()
for h in np.flatnonzero(hist):
    x=tuple((int(h)>>(2*i))&3 for i in range(4))
    for p in permutations(range(4)):
        full[tuple(p[i] for i in x)]+=int(hist[h])
def pattern(x):
    labels=list(dict.fromkeys(x))
    return "".join(str(labels.index(c)) for c in x)
orbits={}
for x,count in full.items():
    orbits.setdefault(pattern(x),Counter())[count]+=1
print("Pinned assignments enumerated:",N,"valid pinned:",int(hist.sum()))
print("Exact full labeled coloring count:",sum(full.values()),"valid labeled outer tuples:",len(full))
print("Outer pattern: {number of full extensions per tuple: number of tuples}",
      {k:dict(v) for k,v in sorted(orbits.items())})
assert len(orbits)==3 and len(full)==60 and sum(full.values())==24*int(hist.sum())
```
