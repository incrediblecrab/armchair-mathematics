```python
from itertools import product
from collections import Counter
import numpy as np

outer = (0, 2, 8, 3)
rims = ((0, 1, 7, 3), (1, 4, 8, 7))
tri = ((0,1,6),(0,2,4),(0,4,6),(1,4,6),
       (2,4,8),(3,5,7),(3,5,8),(5,7,8))

def edges(faces):
    return {tuple(sorted((u,v))) for f in faces for u,v in zip(f, f[1:]+f[:1])}

def neighbors(n, E):
    return [tuple(j if i == v else i for i,j in E if v in (i,j)) for v in range(n)]

def orbit(w):
    d = {}
    return ''.join(str(d.setdefault(c,len(d))) for c in w)

E = edges((outer,)+rims+tri)
N = neighbors(9,E)
print("F degrees",list(map(len,N)),"star neighborhoods",[sorted(N[v]) for v in (2,5,6)])
types = {"0101":"A","0102":"B","0121":"C","0123":"D"}
support, suffice = Counter(), Counter()
ps = [i for i in range(9) if i not in (0,1,4)]
for vals in product(range(4), repeat=len(ps)):
    c = [0,1,None,None,2,None,None,None,None]
    for i,x in zip(ps,vals): c[i]=x
    ok = [len({c[u] for u in ns}) >= min(3,len(ns)) for ns in N]
    if not all(ok[v] for v in (2,5,6)): continue
    words = tuple(orbit(tuple(c[v] for v in r)) for r in rims)
    if all(w in types for w in words):
        pair = ''.join(types[w] for w in words)
        support[pair] += 24
        if all(ok): suffice[pair] += 24
print("adjacent-distinct exterior map counts (stars only)",sorted(support.items()))
print("of these, satisfy entire bare frame",sorted(suffice.items()))

# In each hole insert its 0-to-2 diagonal and put a degree-three guard
# inside each of the two resulting triangles. Check the actual graph.
G = set(E)
guard_faces = []
for r in rims:
    G.add(tuple(sorted((r[0],r[2]))))
    guard_faces.extend(((r[0],r[1],r[2]),(r[0],r[2],r[3])))
for g,f in enumerate(guard_faces,9):
    G.update((u,g) for u in f)
NG = neighbors(13,G)
# Normalization is exact: vertex 6 forces vertices 0,1,4 pairwise distinct.
free = [i for i in range(13) if i not in (0,1,4)]
pop = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
cnt, example = Counter(), {}
for start in range(0,4**len(free),65536):
    k = np.arange(start,min(start+65536,4**len(free)),dtype=np.uint32)
    c = np.empty((13,len(k)),dtype=np.uint8)
    c[0],c[1],c[4] = 0,1,2
    for j,u in enumerate(free): c[u] = (k >> (2*j)) & 3
    b = np.uint8(1) << c
    masks = np.stack([np.bitwise_or.reduce(b[list(ns)],axis=0) for ns in NG])
    valid = np.all(pop[masks] >= np.array([min(3,len(ns)) for ns in NG])[:,None],axis=0)
    for k0 in np.flatnonzero(valid):
        w = tuple(map(int,c[:,k0]))
        p = tuple(orbit(tuple(w[u] for u in r)) for r in rims)
        cnt[p] += 24
        example.setdefault(p,(''.join(map(str,w)),list(map(int,masks[:,k0]))))
print("guarded-diagonal control: V,E",len(NG),len(G),"guards",guard_faces)
print("unrestricted valid maps by rim orbits",sorted(cnt.items()))
print("witness and open-neighborhood masks",example)
```
