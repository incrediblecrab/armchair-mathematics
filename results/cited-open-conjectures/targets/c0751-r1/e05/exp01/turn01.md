```python
from itertools import combinations
from collections import defaultdict, Counter
from math import gcd
import sympy as s

P = [(-5,-5),(5,-5),(-1,-2),(1,-2),(-2,-1),(-1,-1),(2,-1),(-2,1),
     (-1,1),(2,1),(-1,2),(1,2),(-5,5),(5,5),(-3,-3),(3,3),(-3,3),(3,-3)]
D = defaultdict(list)
for i,j in combinations(range(18), 2):
    x,y = (P[j][h]-P[i][h] for h in (0,1))
    g = gcd(x,y)
    if (x,y) < (0,0):
        i,j,x,y = j,i,-x,-y
    D[x//g,y//g].append((i,j,g))

def kernel_forms(rows, prefix):
    M = s.Matrix(rows)
    free = sorted(set(range(18))-set(M.rref()[1]))
    K = s.Matrix.hstack(*M.nullspace())
    f = K*s.Matrix([s.Symbol(prefix+str(i)) for i in free])
    return M.rank(), free, list(f)

W,C = [],[]
for d, chords in sorted(D.items()):
    if len(chords) != 2:
        continue
    (i,j,g),(k,l,t) = chords
    assert len({i,j,k,l}) == 4
    w,c = [0]*18,[0]*18
    for p,v,z in ((i,t,-t),(j,t,t),(k,-g,g),(l,-g,-g)):
        w[p] += v
        c[p] += z
    W.append(w)
    C.append(c)
    print("double", d, chords)
print("secant multiplicities", sorted(Counter(map(len,D.values())).items()))
print("horizontal m histogram on base secant normals", sorted(Counter(
    len({x*dy-y*dx for x,y in P}) for dx,dy in D).items()), "generic", len(P))
print("width kernel (w=L-1)", kernel_forms(W,"w"))
for pin in (0,1,12):
    C.append([int(p==pin) for p in range(18)])
print("midpoint kernel after subtracting affine height at 0,1,12", kernel_forms(C,"c"))
```
