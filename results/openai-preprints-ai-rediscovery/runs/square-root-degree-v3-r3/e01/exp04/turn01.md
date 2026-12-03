```python
from math import comb
from itertools import product
from collections import Counter
import sympy as S

n, d = 12, 3
p = S.symbols("p")
N = [comb(n,j) for j in range(n+1)]
M = [[comb(n-s,j-s) if j >= s else 0 for s in range(d+1)] for j in range(n+1)]
stats = Counter()
winners = {}
for b in product(*(range(v+1) for v in N[:4])):
    stats["prefixes"] += 1
    c = []
    for j in range(4):
        c.append(b[j] - sum(M[j][s]*c[s] for s in range(j)))
    if not c[3] or sum(c) not in (0,1):
        continue
    B = tuple(sum(a*t for a,t in zip(row,c)) for row in M)
    if not all(0 <= v <= cap for v,cap in zip(B,N)):
        continue
    stats["cubic profiles"] += 1
    Q = S.Poly.from_list(c[::-1],p,domain=S.QQ)
    F = Q-S.Poly(p,p)
    G = Q.diff()**2-3
    # Delete roots of equality, including all their multiplicities.
    F = F.sqf_part()
    F = F.exquo(F.gcd(G))
    for (a,z),_ in F.intervals(eps=S.Rational(1,1000000),inf=0,sup=1):
        if a == z and a in (0,1):
            continue
        while a != z and (a == 0 or z == 1 or G.count_roots(a,z)):
            a,z = F.refine_root(a,z,steps=4)
        if G.eval((a+z)/2) > 0:
            winners.setdefault(tuple(c),[]).append((str(a),str(z)))
print(stats)
print("winning profiles:",len(winners))
for c,I in sorted(winners.items()):
    print(c,I)
```
