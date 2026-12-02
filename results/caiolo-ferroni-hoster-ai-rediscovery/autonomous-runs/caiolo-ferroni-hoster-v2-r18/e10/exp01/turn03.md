```python
from pathlib import Path
import sys, json, time
from collections import Counter, defaultdict
from fractions import Fraction

work = Path("/tmp/spike_chow_1feyk1kk")
sys.path.insert(0, str(work))
from search import run, sturm

for s in (5, 6):
    for q in (2, 4, 8, 16):
        for o in range(max(0, 5-q), 4):
            path = work / f"g_{s}_{q}_{o}.json"
            if not path.exists():
                result = run(s, q, o)
                path.write_text(json.dumps([[d,r,g] for (d,r),g in result.items()]))

data = {}
for path in sorted(work.glob("g_*.json")):
    _, s, q, o = path.stem.split("_")
    for d, r, g in json.loads(path.read_text()):
        data[int(s),int(q),int(o),d,r] = tuple(g)
expected = {(s,q,o,d,r) for s in (4,5,6) for q in (2,4,8,16)
            for o in range(max(0,5-q),4) for d in range(3,7)
            for r in range(6,d+2*(s-2)+1)}
assert set(data) == expected
print("total", len(data), "by rank", sorted(Counter(key[-1] for key in data).items()))
print("certificates", sorted(Counter(sturm(g) for g in data.values()).items()))

def ratio(g):
    a,b,c = g
    return Fraction(b*b-4*a*c,b*b)

six = sorted((ratio(g),key,g) for key,g in data.items() if key[-1]==6)
print("rank-six extrema (ratio, (s,q,o,d,r), G)", six[0], six[-1])
for q in (2,4,8,16):
    print("q",q,"rank-six minimum",next(v for v in six if v[1][1]==q))

diffs = Counter()
for (s,q,o,d,r),g in data.items():
    if (s,q,o+2,d,r) in data:
        g1,g2 = data[s,q,o+1,d,r],data[s,q,o+2,d,r]
        diffs[r,all(a+c==2*b for a,b,c in zip(g,g1,g2))]+=1
print("exact affine-overlap second-difference tests",sorted(diffs.items()))
print("rank-six signs of change in D/B^2 under increasing overlap",
      sorted(Counter((a>b)-(a<b)
                     for (s,q,o,d,r),g in data.items()
                     if r==6 and (s,q,o+1,d,r) in data
                     for a,b in [(ratio(data[s,q,o+1,d,r]),ratio(g))]).items()))
```
