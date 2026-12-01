```python
from pathlib import Path
import sys, time, json
from collections import Counter, defaultdict
from functools import cache
from itertools import product

work = Path("/tmp/dual_chow_fibers_piat4gvi")
sys.path.insert(0, str(work))
from fibers import *

start = time.monotonic()
full = mask(D)
spanning = [i for i in range(0, 256, 2) if span(i) == full]
orbits = Counter(canon(i, j, full) for i in spanning for j in spanning)
print("Spanning subsets, labelled ordered pairs, simultaneous GL orbits:",
      len(spanning), sum(orbits.values()), len(orbits), flush=True)
print("Orbit counts by overlap:",
      sorted(Counter((i & j).bit_count() for i, j, c in orbits).items()), flush=True)

signature = cache(signature)
by_rank = Counter()
by_overlap = Counter()
distinct = defaultdict(set)
records = []
bad = []
dims = [(u,u) for u in range(2,8)] + [
    (s,t) for s,t in product(range(2,8), repeat=2) if s != t
]

for idx, (g, orbit_size) in enumerate(sorted(orbits.items()), 1):
    i,j,c = g
    overlap = (i & j).bit_count()
    for s,t in dims:
        r = s+t+3
        h = decode(solve(g,s,t)[1], r)
        q = gamma(h)
        sig = signature(q)
        d = (r-1)//2
        by_rank[r,sig] += 1
        by_overlap[overlap] += 1
        distinct[r].add(q)
        records.append([i,j,s,t,q])
        if sig != (d,d,0,1):
            cert = signature(h)
            bad.append((i,j,s,t,h,q,sig,cert))
            print("EXCEPTION: masks use bit d for direction d; i,j,s,t,H,Q,Q-Sturm,H-Sturm:",
                  bad[-1], flush=True)
    if idx % 25 == 0:
        print("orbits finished",idx,"elapsed",round(time.monotonic()-start,1),flush=True)

with (work/"nonzero_direction_sweep.json").open("w") as out:
    json.dump(records,out,separators=(",",":"))
print("Cases by overlap:", sorted(by_overlap.items()))
print("Rank, (square-free degree, V(-inf), V(0), sign at 0), cases:", sorted(by_rank.items()))
print("Distinct Q by rank:", [(r,len(v)) for r,v in sorted(distinct.items())])
print("Total orbit-parameter cases:",len(records),"labelled cases:",sum(orbits.values())*len(dims),
      "exceptions:",len(bad),"seconds:",round(time.monotonic()-start,2))
```
