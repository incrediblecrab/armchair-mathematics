```python
from itertools import combinations
from math import gcd
from collections import Counter
from pysat.solvers import Minicard
from time import monotonic

def canonical(t):
    t = sorted(t)
    g = gcd(*(x - t[0] for x in t[1:]))
    u = tuple((x - t[0]) // g for x in t)
    return min(u, tuple(u[-1] - x for x in reversed(u)))

classes18 = sorted({canonical((0, *c, 18)) for c in combinations(range(1, 18), 3)
                    if gcd(18, *c) == 1})
flag = {p: 58 + i for i, p in enumerate(classes18)}

with Minicard() as s:
    s.add_clause([1])
    s.add_atmost(list(range(-57, 0)), 44)
    for d in range(1, 19):
        for a in range(57 - 3*d):
            s.add_clause([-(a + j*d + 1) for j in range(4)])
    for d in range(1, 15):
        for a in range(57 - 4*d):
            s.add_atmost(list(range(a+1, min(58, a+2+17*d), d)), 4)
    for p, f in flag.items():
        for u in {p, tuple(18-x for x in reversed(p))}:
            for d in range(1, 4):
                for a in range(57 - 18*d):
                    s.add_clause([f] + [-(1+a+d*x) for x in u])
    s.add_atmost(list(flag.values()), 1)
    start = monotonic()
    survivors = {}
    while s.solve():
        model = {v for v in s.get_model() if v > 0}
        S = sorted(v-1 for v in model if v <= 57)[:13]
        short = Counter(canonical(t) for t in combinations(S, 5))
        short = {p: n for p, n in short.items() if p[-1] <= 18}
        assert len(short) == 1
        p, = short
        assert p[-1] == 18 and flag[p] in model
        assert all(not all(a+j*d in S for j in range(4))
                   for d in range(1, 19) for a in range(57-3*d))
        survivors[p] = S
        if len(survivors) <= 12:
            print("Only short class:", p, "copies:", short[p], "support:", S, flush=True)
        s.add_clause([-flag[p]])
        if monotonic() - start > 200:
            print("Stopped early; class list below is partial.", flush=True)
            break
    else:
        print("All attainable singleton classes enumerated.")
    print("Count:", len(survivors), "classes:", sorted(survivors), flush=True)
```
