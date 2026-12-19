```python
from itertools import product, combinations
from collections import Counter
from time import monotonic
import numpy as np
from scipy.spatial import ConvexHull
from sympy import Matrix

X = list(product(range(3), repeat=2))
G = [tuple(3*((x+a)%3) + (y+b*x+c)%3 for x,y in X)
     for a,b,c in product(range(3), repeat=3)]
subs = set(combinations(range(9), 4))
O = []
while subs:
    v = min(subs)
    o = {tuple(sorted(g[i] for i in v)) for g in G}
    O.append(o)
    subs -= o
print("Orbit numbering (index, representative, size):",
      [(i,min(o),len(o)) for i,o in enumerate(O)])

# Row reversal, independent row shifts, and simultaneous y reversal
# normalize G. Compute their actual action on the six subset orbits.
oi = {v:i for i,o in enumerate(O) for v in o}
Nacts = set()
gs = set(G)
for ax,ay in product((1,2),repeat=2):
    for shift in product(range(3),repeat=3):
        p = tuple(3*(ax*x%3) + (ay*y+shift[x])%3 for x,y in X)
        inv = tuple(p.index(i) for i in range(9))
        assert all(tuple(p[g[inv[i]]] for i in range(9)) in gs for g in G)
        Nacts.add(tuple(oi[tuple(sorted(p[i] for i in min(o)))] for o in O))
def images(mask):
    return {sum(1<<p[j] for j in range(6) if mask>>j&1) for p in Nacts}
reps = sorted({min(images(m)) for m in range(1,64)})
print("Induced permutations:",len(Nacts),"; union representatives:",len(reps))
t = monotonic()
for m in reps:
    verts = sorted(set.union(*(o for i,o in enumerate(O) if m>>i&1)))
    v = np.array([[int(i in s) for i in range(8)] for s in verts])
    d = Matrix(v-v[0]).rank()
    if d == 8:
        h = ConvexHull(v)
        nf = len(np.unique(np.round(h.equations,8),axis=0))
        print("mask, equivalents, vertices, dim, candidate facets, boundary simplices:",
              m,len(images(m)),len(v),d,nf,len(h.simplices),flush=True)
    else:
        print("lower dimensional:",m,len(images(m)),len(v),d,flush=True)
print("elapsed:",round(monotonic()-t,2))
```
