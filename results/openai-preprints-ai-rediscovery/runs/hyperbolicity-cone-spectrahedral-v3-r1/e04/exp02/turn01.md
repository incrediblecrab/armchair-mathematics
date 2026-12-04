```python
from itertools import combinations
import sympy as sp

pairs = dict(zip("ABCD", [(0,1), (2,3), (4,5), (6,7)]))
forbidden = {frozenset(pairs[X] + pairs[Y]) for X,Y in combinations(pairs,2) if X+Y != "CD"}
bases = [I for I in combinations(range(8),4) if frozenset(I) not in forbidden]
x = sp.symbols("x1:9")
t = sp.symbols("t", real=True)
v = (0,0,0,0,0,0,1,-1)

def contract(S):
    S = set(S)
    r = max(len(S.intersection(I)) for I in bases)
    q = sum(sp.prod(x[i] for i in I if i not in S) for I in bases if len(S.intersection(I))==r)
    return r, q

for name in list(pairs) + ["".join(z) for z in combinations(pairs,2)]:
    S = tuple(i for X in name for i in pairs[X])
    r,q = contract(S)
    print(name, "rank",r, "q(t1-v)", sp.expand(q.subs({xi:t-vi for xi,vi in zip(x,v)})),
          "q(x)" ,q)
```

