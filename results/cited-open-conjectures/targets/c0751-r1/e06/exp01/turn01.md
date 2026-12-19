```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
import sympy as sp

def A(k):
    return ([(3*i-1, -1) for i in range(-k, k+2)]
            + [(2*i-1, 0) for i in range(-3*k-2, 3*k+4) if i != 1]
            + [(3*i+1, 1) for i in range(-k-1, k+1)]
            + [(-1, 2)])

def twice(B):
    chords = defaultdict(list)
    for i, j in combinations(range(len(B)), 2):
        x, y = B[i]
        dx, dy = B[j][0]-x, B[j][1]-y
        g = gcd(dx, dy)
        if dy < 0 or (dy == 0 and dx < 0):
            i, j, dx, dy = j, i, -dx, -dy
        chords[dx//g, dy//g].append((i, j, g))
    return [(d, *v) for d, v in sorted(chords.items()) if len(v) == 2]

for k in (1, 5):
    B, C = A(k), twice(A(k))
    print("shadow", k, "points", len(B), "twice directions", len(C))
    print("by dy and scales", sorted(Counter((d[1], min(g,t), max(g,t))
          for d,(i,j,g),(r,s,t) in C).items()))
    print("unused", [p for i,p in enumerate(B)
          if all(i not in (a,b,c,e) for _,(a,b,_),(c,e,_) in C)])
    for name in ("width", "twice-midpoint"):
        rows = []
        for d,(i,j,g),(r,s,t) in C:
            row = [0]*len(B)
            sign = 1 if name == "width" else -1
            for v,coef in ((i,sign*t),(j,t),(r,-sign*g),(s,-g)):
                row[v] += coef
            rows.append(row)
        row = [0]*len(B)
        row[-1] = 1
        rows.append(row)
        M = sp.Matrix(rows)
        ker = M.nullspace()
        print(name, "rank incl. top pin", len(B)-len(ker), "nullity", len(ker))
        groups = defaultdict(list)
        for i,p in enumerate(B):
            form = tuple(v[i] for v in ker)
            opp = tuple(-a for a in form)
            if opp in groups and form not in groups:
                groups[opp].append(("-",p))
            else:
                groups[form].append(("+",p))
        print("equal/opposite homogeneous forms:",
              [pts for f,pts in groups.items() if len(pts)>1 or not any(f)])
    if k == 1:
        for d,(i,j,g),(r,s,t) in C:
            print(d, B[i], B[j], g, B[r], B[s], t)
```

