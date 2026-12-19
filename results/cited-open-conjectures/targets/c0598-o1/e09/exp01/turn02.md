```python
from domrim_166h0hii import *
from collections import Counter
import time

def graph(seq):
    G = RIM
    for t in seq:
        G = extend(G,t)
    return G

front = [()]
start = time.monotonic()
for depth in range(5):
    nxt, sizes, splits, closed = [], [], [], []
    for i,seq in enumerate(front):
        if time.monotonic()-start > 235:
            print("budget: untouched at depth",depth,len(front)-i,"next layer",len(nxt))
            break
        G = graph(seq)
        A = Arena(G)
        omitted = A.split()
        sizes.append(len(A.T))
        if omitted is None:
            print("UNRESTRICTED SEED SURVIVES",seq,G,pathcounts(G),A.solve(A.seed,True),flush=True)
            raise SystemExit
        if omitted:
            reps = orbit_reps(G,omitted)
            splits.append((seq,reps))
            nxt.extend(seq+(t,) for t in reps)
        else:
            closed.append(seq)
    print("depth",depth,"tested/total",len(sizes),len(front),"closed",len(closed),
          "split sizes",dict(Counter(len(r) for _,r in splits)),
          "next",len(nxt),"type range",(min(sizes),max(sizes)) if sizes else None,
          "seconds",round(time.monotonic()-start,1),flush=True)
    print("splits",splits[:30],flush=True)
    if not nxt or len(sizes)!=len(front):
        break
    front = nxt
```
