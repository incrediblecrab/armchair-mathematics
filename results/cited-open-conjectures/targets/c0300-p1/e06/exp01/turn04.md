```python
from itertools import combinations
from functools import cache
from math import gcd
from collections import Counter
import numpy as np

# Compress the 130 extension certificates into a short menu of patch laws.
# Each law is an eight-color assignment; only its coupling to the exterior varies.
cols = [(1,) + tuple(m >> j & 1 for j in range(4)) for m in range(16)] + [(8,3,3,3,3)]
@cache
def det(b):
    n = len(b)
    return 1 if not n else sum((-1)**(n-1+j)*cols[i][n-1]*det(b[:j]+b[j+1:])
                               for j,i in enumerate(b) if cols[i][n-1])
vertices = set()
for b in combinations(range(16),5):
    d = det(b)
    if not d:
        continue
    a = [det(b[:j]+(16,)+b[j+1:]) for j in range(5)]
    if min(x*d for x in a) < 0:
        continue
    v = [0]*16
    for j,x in zip(b,a):
        v[j] = abs(x)
    g = gcd(*v,abs(d))
    vertices.add(tuple(x//g for x in v)+(abs(d)//g,))
V = np.array(sorted(vertices), dtype=int)
assert len(V) == 130

# A disjoint coupling exists iff the exterior mask is stochastically
# dominated under inclusion by the complement of the interior port mask.
up = [u for u in range(1<<16) if all(not(u>>m&1) or all(
    u>>(m|(1<<i))&1 for i in range(4)) for m in range(16))]
U = np.array([[u>>m&1 for m in range(16)] for u in up],dtype=int)
assert len(U)==168
need = V[:,:16] @ U.T

triples = [x for x in range(256) if x.bit_count()==3]
X,Y = 7,56
sides = {}
for a in triples:
    for c in triples:
        if a&X or c&Y:
            continue
        b = next((b for b in triples if not b&(a|c)),None)
        if b is not None:
            sides[a,c] = b
histograms = {}
for (a,c),b in sides.items():
    for (f,d),e in sides.items():
        law = (X,a,b,c,Y,d,e,f)
        avail = [sum((1-(law[p]>>j&1))<<i for i,p in enumerate((1,3,5,7)))
                 for j in range(8)]
        hist = tuple(avail.count(m) for m in range(16))
        histograms.setdefault(hist,law)

menu = {}
for hist,law in histograms.items():
    cap = np.asarray(hist) @ U.T
    covered = np.flatnonzero(np.all(need <= V[:,16,None]*cap,axis=1))
    key = sum(1<<int(i) for i in covered)
    menu.setdefault(key,law)
keys = sorted(menu,key=lambda k:(-k.bit_count(),k))
maximal = []
for k in keys:
    if k and not any(k&s==k for s in maximal):
        maximal.append(k)
target = (1<<len(V))-1
possible = 0
for k in maximal:
    possible |= k
print("distinct eight-color complement laws:",len(histograms),
      "distinct coverage sets:",len(menu),"maximal:",len(maximal),
      "covered:",possible.bit_count(),"/",len(V))

chosen = []
left = possible
while left:
    x = max(maximal,key=lambda k:(k&left).bit_count())
    chosen.append(x)
    left &= ~x
# Look for a shorter certificate, not a proof of minimum menu size.
for i,x in enumerate(maximal):
    if x==possible:
        chosen=[x]
        break
    y=next((y for y in maximal[i+1:] if x|y==possible),None)
    if y is not None:
        chosen=[x,y]
        break
if len(chosen)>3 and len(maximal)<350:
    found = next(((x,y,z) for i,x in enumerate(maximal) for j in range(i+1,len(maximal))
                  for y in (maximal[j],) for z in maximal[j+1:] if x|y|z==possible),None)
    if found:
        chosen=list(found)
cum=0
edges=[(i,(i+1)%8) for i in range(8)]+[(0,4)]
for x in chosen:
    law=menu[x]
    assert all(v.bit_count()==3 for v in law) and all(not law[i]&law[j] for i,j in edges)
    print("patch law (vertex color-bitsets 0..7):",law,
          "covers",x.bit_count(),"new",(x&~cum).bit_count())
    cum |= x
assert cum==possible
print("uncaptured exterior vertices by denominator:",dict(Counter(
    int(v[-1]) for i,v in enumerate(V) if not (cum>>i&1))))
```
