```python
from pathlib import Path
from collections import Counter
import sys, time

work = next(Path(".").glob("biclique4-*/engine.py")).parent
sys.path.insert(0,str(work))
from engine import *

def first_layer():
    cache = {}
    start = time.monotonic()
    for label,mult,g in seeds():
        if any(code(g,S) in P6 for S in combinations(range(8),6)):
            continue
        if g not in cache:
            req = rootreq()
            M = Model(g)
            assert M.settle(req)[0]=="fixed"
            src,D,reply = M.obligation(req)
            rows = []
            for v in reply:
                m = M.masks[v-8] if v>=8 else None
                A = Model(extend(g,m) if m is not None else g)
                r = 8 if m is not None else v
                req1 = req | {(D,r)}
                status = A.settle(req1)
                if status[0]=="fixed":
                    src1,D1,R1 = A.obligation(req1)
                    nextsz = len(R1) if R1 is not None else -1
                else:
                    nextsz = 0
                rows.append((v if m is None else ~m,status,nextsz))
            cache[g] = (src,D,rows)
        src,D,rows = cache[g]
        print(label, "old/new",sum(v>=0 for v,_,_ in rows),sum(v<0 for v,_,_ in rows),
              "eliminated",dict(Counter(st for _,st,_ in rows if st[0]!="fixed")),
              "live:(reply,next width)", [(v if v>=0 else ("mask",~v),w)
                                           for v,st,w in rows if st[0]=="fixed"],flush=True)
    print("seconds",round(time.monotonic()-start,1),"distinct labeled roots",len(cache))
first_layer()
```
