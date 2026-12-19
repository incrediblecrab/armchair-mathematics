```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd
from time import monotonic
from pysat.solvers import Minicard

@lru_cache(None)
def norm(t):
    g = gcd(*t)
    u = tuple(x // g for x in t)
    return min(u, tuple(u[-1] - x for x in reversed(u)))

def cls(t):
    return norm(tuple(x - t[0] for x in t))

def orientations(p):
    return sorted({p, tuple(p[-1] - x for x in reversed(p))})

P = sorted({cls((0, *c, 18)) for c in combinations(range(1, 18), 3)
            if gcd(18, *c) == 1})
flag = {p: 58+j for j, p in enumerate(P)}

# If a 13-set avoids normalized span <=17, x4-x0, x8-x4,
# x12-x8 are each >=18 (zero-based ranks). Their sum is <=56,
# so at least one is 18 and starts at one of these seven offsets.
# Also some residue mod 3 has five points, necessarily spanning 54.
# Thus every possible singleton class has BOTH of the following seeds.
seeds = {}
for p in P:
    good = set()
    for u in orientations(p):
        for a in (0, 18, 19, 20, 36, 37, 38):
            for v in orientations(p):
                for r in range(3):
                    t = tuple(sorted({0} | {a+x for x in u} | {r+3*x for x in v}))
                    m = sum(1 << x for x in t)
                    if any(m & (m >> d) & (m >> (2*d)) & (m >> (3*d))
                           for d in range(1, 19)):
                        continue
                    if all(q[-1] > 18 or q == p for q in map(cls, combinations(t, 5))):
                        good.add(t)
    if good:
        seeds[p] = sorted(good, key=lambda t: (-len(t), t))
print("Classes surviving the necessary double-seed check:", len(seeds),
      "of", len(P), "; seed pairs after deduplication:", sum(map(len, seeds.values())),
      flush=True)

with Minicard() as s:
    s.add_clause([1])
    s.add_atmost(list(range(-57, 0)), 44)
    for d in range(1, 19):
        for a in range(57 - 3*d):
            s.add_clause([-(1+a+j*d) for j in range(4)])
    for d in range(1, 15):
        for a in range(57 - 4*d):
            s.add_atmost(list(range(1+a, min(58, 2+a+17*d), d)), 4)
    for p in P:
        for u in orientations(p):
            for d in (1, 2, 3):
                for a in range(57 - 18*d):
                    s.add_clause([flag[p]] + [-(1+a+d*x) for x in u])

    start = monotonic()
    hits = {}
    finished = 0
    for p in sorted(seeds, key=lambda p: (len(seeds[p]), p)):
        fixed = [-flag[q] for q in P if q != p]
        for t in seeds[p]:
            if s.solve(assumptions=fixed + [1+x for x in t]):
                S = sorted(x-1 for x in s.get_model() if 1 <= x <= 57)[:13]
                C = Counter(map(cls, combinations(S, 5)))
                assert len(S) == 13 and {q for q in C if q[-1] <= 18} == {p}
                hits[p] = S
                if len(hits) <= 12:
                    print("Singleton:", p, "copies:", C[p], "support:", S, flush=True)
                break
        finished += 1
        if monotonic() - start > 155:
            break
    print("Fully tested seed-bearing classes:", finished, "/", len(seeds),
          "; attainable singleton classes:", len(hits), sorted(hits), flush=True)
```
