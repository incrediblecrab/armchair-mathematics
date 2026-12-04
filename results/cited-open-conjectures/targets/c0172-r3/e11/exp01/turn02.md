```python
import os, sys, time
os.chdir("/tmp/link_transfer_0bi_7urh")
sys.path.insert(0, os.getcwd())
from transfer import *

t = time.monotonic()
with np.load("bare.npz") as f:
    E = [f[f"E{i}"].copy() for i in (1,2,3)]

for step in range(8):
    letters = [('C',0,C),('R',1,R)] + [
        (str(k),k,e) for k,e in enumerate(E,1)]
    pools, processed = paths(letters, verbose=True)
    F = commons(pools)
    print("depth",step+1,"path minima",[len(p) for p in pools],
          "expanded",processed,"input",[int(e.sum()) for e in E],
          "guaranteed",[int(e.sum()) for e in F],
          "lost",[int(np.count_nonzero(e & ~f)) for e,f in zip(E,F)],
          flush=True)
    if all(included(e,f) for e,f in zip(E,F)):
        np.savez("nested.npz", **{f"E{i}":e for i,e in enumerate(E,1)},
                 **{f"P{k}":np.array([a for a,_ in p]) for k,p in enumerate(pools)})
        break
    E = [e & f for e,f in zip(E,F)]
print("seconds",round(time.monotonic()-t,2))
```
