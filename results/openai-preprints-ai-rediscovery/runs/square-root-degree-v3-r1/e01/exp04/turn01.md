```python
from math import comb
from itertools import product
from collections import Counter
import sympy as s

def layer(n, c, k):
    return sum(comb(n-j, k-j)*a for j,a in enumerate(c) if j <= k)

c13 = (0,7,-17,10,1)
print("13-bit layer counts:", [layer(13,c13,k) for k in range(14)])
# On six positive singleton coordinates, extrapolate the value at weight 6
# from the layer sums at weights 0,...,4, since the degree is <=4.
w = [(-1)**(4-j)*comb(6-j-1,4-j) for j in range(5)]
print("six-coordinate extrapolation:", w,
      "upper bound:", sum(a*b for a,b in zip(w,[0,6,15,19,15])))

x = s.symbols('x')
profiles = []
# Once A0,...,A3 are given, choosing A8 in {0,1} is equivalent
# to choosing c4 = A8 - sum(c0,...,c3), thus also determines A4.
for A0,A1,A2,A3,A8 in product(range(2),range(9),range(29),range(57),range(2)):
    c = [A0]
    for j,A in enumerate([A1,A2,A3],1):
        c.append(A-layer(8,c,j))
    c.append(A8-sum(c))
    if c[-1] and all(0 <= layer(8,c,k) <= comb(8,k) for k in range(4,8)):
        profiles.append(tuple(c))
print("feasible quartic count profiles:", len(profiles))

hits = []
for c in profiles:
    Q = s.Poly.from_list(c[::-1],x,domain=s.ZZ)
    F = Q-s.Poly(x,x)
    D = Q.diff()
    roots = s.polys.polytools.intervals([F,D-2,D+2], inf=0,sup=1)
    for (a,b),ids in roots:
        if 0 not in ids or 1 in ids or 2 in ids or a == b in (0,1):
            continue
        if abs(D.eval((a+b)/2)) > 2:
            hits.append((c,(a,b)))
            break
print("exact interior fixed-point hits:", len(hits))
print("by (Q(0),Q(1)):",dict(Counter((c[0],sum(c)) for c,_ in hits)))
for c,I in hits[:80]:
    print(c, I, [layer(8,c,k) for k in range(9)])
```
