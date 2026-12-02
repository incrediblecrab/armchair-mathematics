```python
from itertools import product, combinations
from collections import Counter
from math import gcd
import numpy as np
import sympy as sp

hex2 = [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
edges = [(i,(i+1)%6) for i in range(6)]
P = [(*u,0,0,0,0) for u in hex2] + [(0,0,*u,0,0) for u in hex2]
P += [(0,0,0,0,1,0),(0,0,0,0,0,1),(-2,-2,0,0,-1,-1)]
facets = [(*a,*(6+i for i in b),*c) for a,b,c in
          product(edges,edges,combinations(range(12,15),2))]

def convex_masks(vertices, facets):
    V = sp.Matrix(vertices)
    n = V.rows
    rows = set()
    for F in facets:
        U = V[list(F),:]
        assert abs(U.det()) == 1
        coords = V * U.inv()
        for i in range(n):
            if i in F:
                continue
            r = [0]*n
            r[i] = 1
            for j, a in zip(F,coords.row(i)):
                r[j] -= int(a)
            assert sum(r) > 0
            rows.add(tuple(r))
    C = np.array(sorted(rows),dtype=np.int16)
    masks = np.arange(1<<n)
    H = ((masks[:,None] >> np.arange(n)) & 1).astype(np.int16)
    keep = np.ones(len(masks),dtype=bool)
    for r in C:
        v = H @ r
        keep &= (v >= 0) & (v <= r.sum())
    return masks[keep], H[keep], len(C)

masks,H,nc = convex_masks(P, facets)
extra,_,nh = convex_masks(hex2,edges)
print("convexity tests (distinct inequalities, passing colorings):",
      "P",(nc,len(H)), "independent hexagon",(nh,len(extra)),
      "free sum passing",len(H)*len(extra))

# A maximal projected clique is an edge of each hexagon and the whole
# triangle. Shear off the heights on the basis consisting of both edges
# and e5,e6. The remaining two quotient coordinates of v minus a basis
# vertex are (-D,Z), so the simplex lattice index is gcd(D,Z).
Dvals=[]; indices=[]
for i,j in edges:
    a,b = list(map(int, sp.Matrix([[1,1]]) * sp.Matrix([hex2[i],hex2[j]]).inv()))
    D = 3+2*(a+b)
    Z = H[:,12:15].sum(axis=1)+2*(a*H[:,i]+b*H[:,j])
    Dvals.append(D)
    indices.append(np.gcd(D,Z))
indices=np.array(indices).T
ok = (indices==1).all(axis=1)
print("base volumes by first hexagon edge:",Dvals)
print("maximum forced simplex index histogram:",sorted(Counter(map(int,indices.max(axis=1))).items()))
print("passing convexity and all these clique indices: P",int(ok.sum()),
      "free sum",int(ok.sum())*len(extra))
print("surviving (first hex mask, triangle mask) classes:",
      sorted({(int(m)&63,int(m)>>12) for m in masks[ok]}))
print("extra hex masks:",list(map(int,extra)))
```
