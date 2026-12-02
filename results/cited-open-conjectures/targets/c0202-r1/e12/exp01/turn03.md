```python
from pathlib import Path
from collections import Counter
import json, runpy, time

work = Path("/tmp/dd-splits-sko838ib")
E = runpy.run_path(str(work/"experiment.py"))
start = time.monotonic()
totals = Counter()
for n in range(40,129):
    f = work/f"n{n}.json"
    rec = json.loads(f.read_text()) if f.exists() else E["scan"](n,192,work)
    totals.update(rec["stats"])
    totals["pending"] += len(rec["pending"])
    if n%10 == 0 or n == 128:
        print("through",n,dict(totals),"elapsed",round(time.monotonic()-start,1),flush=True)

for n,p,j in [(40,2,1),(41,5,11),(127,2,1),(128,4,3),(127,11,439)]:
    N = 1<<n
    H = N>>p
    C = j*H
    rec = json.loads((work/f"n{n}.json").read_text())
    row = next((v for v in rec["pending"] if v[:2]==[p,j]),None)
    if row is None:
        continue
    for s,off in [(-1,2),(1,5)]:
        if row[off]!=-2:
            continue
        r = row[off+1]
        trace = []
        end,last,jumps = E["seek"](n,N,r,s,max(1,C-H) if s<0 else C,
                                   C-1 if s<0 else min(N//2-1,C+H-1),4096,trace)
        print("probe",n,p,j,s,"status",end,"extra jumps",jumps,
              "rank advance",abs(last-r),"first (i,step)",[(t[2],abs(t[1]-t[0])) for t in trace[:10]],
              "last (i,step)",[(t[2],abs(t[1]-t[0])) for t in trace[-3:]],flush=True)
```
