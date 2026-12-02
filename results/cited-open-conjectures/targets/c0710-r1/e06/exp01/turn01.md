```python
from collections import Counter
from itertools import combinations
from math import isqrt
from random import Random
from shutil import which
from importlib.util import find_spec

print("arithmetic backends:", {s: which(s) for s in ("sage","gp","magma","mwrank")},
      {s: bool(find_spec(s)) for s in ("cypari2","sage","flint")})

# Zero-based minimum spans for 2,...,12 hits, using the known short-window
# bounds through N=51. Four hits in span 3 are separately forbidden by Fermat.
span = {2:1, 3:2, 4:4, 5:7, 6:12, 7:15, 8:22, 9:26, 10:35, 11:40, 12:51}
rng = Random(260211)
seen = set()
freq, sym = Counter(), Counter()
tries = 0
while len(seen) < 2048 and tries < 2000000:
    tries += 1
    end = rng.randrange(52,57)
    xs = (0, *sorted(rng.sample(range(1,end),11)), end)
    if any(xs[j+k-1]-xs[j] < d for k,d in span.items() for j in range(14-k)):
        continue
    mask = sum(1 << x for x in xs)
    if any(mask & (mask >> d) & (mask >> (2*d)) & (mask >> (3*d))
           for d in range(1,end//3+1)):
        continue
    if mask & (mask>>2) & (mask>>13) & (mask>>22) & (mask>>33) & (mask>>35):
        continue
    xs = min(xs, tuple(end-x for x in reversed(xs)))
    if xs in seen:
        continue
    seen.add(xs)
    patterns = set()
    for j,x in enumerate(xs[:-5]):
        near = [z-x for z in xs[j+1:] if z-x <= 28]
        for tail in combinations(near,5):
            p = (0,)+tail
            r = tuple(p[-1]-v for v in reversed(p))
            patterns.add(min(p,r))
    freq.update(patterns)
    sym.update(p for p in patterns if all(p[i]+p[5-i]==p[5] for i in (1,2)))

bench = [i for i in range(57) if isqrt(1+24*i)**2 == 1+24*i]
print("benchmark",bench,"attempts",tries,"distinct normalized masks",len(seen))
print("one surviving combinatorial mask:",min(seen) if seen else None)
print("overall sextets (masks containing at least one translate/reflection):",freq.most_common(10))
print("symmetric sextets (two explicit elliptic quotients):",sym.most_common(30))
```
