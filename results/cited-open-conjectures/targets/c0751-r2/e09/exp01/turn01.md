```python
from itertools import combinations
from collections import Counter
import importlib.util, shutil

def matchings(s):
    if not s:
        yield ()
        return
    a, *rest = s
    for j,b in enumerate(rest):
        for t in matchings(rest[:j]+rest[j+1:]):
            yield ((a,b),)+t

def reverse_pairs(t):
    return tuple(sorted((10-b,10-a) for a,b in t))

seeds = {t for s in combinations(range(11),6) for t in matchings(s)}
print("three disjoint equal-step pair seeds: raw, reversal-fixed, orbits",
      len(seeds),sum(t==reverse_pairs(t) for t in seeds),
      sum(t<=reverse_pairs(t) for t in seeds))

# In a spatial solution choose an edge of the convex hull of the steps,
# and project step values by an affine functional taking its minimum 0
# on that edge and its maximum 1 on the opposite supporting face.
# The resulting scalar step word has >=4 zeros and >=2 ones (hull vertex
# multiplicities). Each extremal multiplicity is even by the plane test:
# the number of distinct partial sums after subtracting that slope is
# exactly 12 minus its multiplicity. Interior entries are strictly in (0,1).
patterns=Counter()
for z in (4,6,8,10):
    for o in (2,4,6,8):
        if z+o>11: continue
        for Z in combinations(range(11),z):
            for O in combinations(sorted(set(range(11))-set(Z)),o):
                w=tuple(0 if i in Z else 1 if i in O else 2 for i in range(11))
                if w<=w[::-1]: patterns[z,o,11-z-o]+=1
print("projected support masks modulo reversal (zeros, ones, unknowns):",dict(patterns))

print("available exact-search backends:",
      {s: bool(importlib.util.find_spec(s)) for s in ("z3","pysat","numba","sympy","cysignals")},
      {s:shutil.which(s) for s in ("g++","clang++","z3")})
```
