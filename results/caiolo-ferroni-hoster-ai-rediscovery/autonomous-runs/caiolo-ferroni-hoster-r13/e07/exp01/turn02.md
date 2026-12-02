```python
from pathlib import Path
import sys, json, time
from math import comb
from collections import Counter

work = Path("/tmp/fourclass_uvp98pox")
sys.path.insert(0, str(work))
from gain import Engine, sturm

start = time.monotonic()
E = Engine()
values = E.compute(tuple(range(1, 18)), W=224, rmax=16)
old = json.loads((work / "grid.json").read_text())
weights = {}
degrees = Counter()
for v in E.V:
    if min(v) == 0 or v > v[::-1]:
        continue
    for r in range(7, sum(v) + 1):
        a = [values[v, m, r] for m in range(1, 18)]
        w = []
        while a:
            w.append(a[0])
            a = [tuple(y-x for x,y in zip(p,q)) for p,q in zip(a,a[1:])]
        # A flag with largest proper flat F has degree at most rk(F) in m:
        # each nonzero block contributes (m-1)_(p-1) with p <= block size;
        # its graphic lower interval is then fixed. The zero block recurses.
        assert all(not any(row) for row in w[r:]), (v,r,w[r:])
        while not any(w[-1]):
            w.pop()
        weights[v,r] = w
        degrees[r,len(w)-1] += 1

def ev(w,m):
    return tuple(sum(comb(m-1,j)*a for j,a in enumerate(col) if j<m)
                 for col in zip(*w))

for v,m,r,g in old:
    v = min(tuple(v),tuple(reversed(v)))
    assert ev(weights[v,r],m) == tuple(g), (v,m,r)
(work/"newton.json").write_text(json.dumps([(v,r,w) for (v,r),w in weights.items()]))
print("interpolated",len(weights),"canonical size/rank pairs; matched all",len(old),
      "old records including held-out m=32; seconds",round(time.monotonic()-start,1),flush=True)
print("degree in m by rank",sorted(degrees.items()))
hist = Counter()
exceptions = []
for (v,r),w in weights.items():
    for j,p in enumerate(w):
        if not any(p):
            hist["zero"] += 1
            continue
        s = sturm(p)
        if p[0]>0 and p[-1]>0 and s==((r-1)//2, (r-1)//2, 0):
            hist["full simple negative"] += 1
        else:
            hist["other"] += 1
            if len(exceptions)<6:
                exceptions.append((v,r,j,p,s))
print("Newton weight screen centered at m=1",dict(hist),"exceptions",exceptions)
```
