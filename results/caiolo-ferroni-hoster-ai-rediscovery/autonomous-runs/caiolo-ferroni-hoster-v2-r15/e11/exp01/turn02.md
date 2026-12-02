```python
from pathlib import Path
from collections import Counter, defaultdict
from functools import reduce
from math import gcd
import numpy as np

def load(r):
    a = np.load(Path("/tmp/freedom_chow_ubg6xohd") / f"r{r}.npz")
    by_g = defaultdict(list)
    by_k = {}
    for k,g in zip(a["K"].tolist(), a["G"].tolist()):
        c = reduce(gcd,g)
        p = tuple(v//c for v in g)
        by_g[p].append((tuple(k),c))
        by_k[tuple(k)] = (p,c)
    return by_k, by_g

def brief(k):
    return tuple((i+2,n) for i,n in enumerate(k) if n)

for r in (9,11):
    D, groups = load(r)
    print("rank",r,"positive endpoints",min(p[0] for p in groups),
          min(p[-1] for p in groups))
    print("primitive classes by total number marked (min,max):",
          sorted(Counter((min(sum(k) for k,c in terms),max(sum(k) for k,c in terms))
                         for terms in groups.values()).items()))
    binary = {k:p for k,(p,c) in D.items() if max(k)<=1}
    print("binary exponent vectors",len(binary),"primitive classes",len(set(binary.values())))
    if r==9:
        print("single occupied layer, (layer,k,primitive constant,primitive linear,content)")
        print([(i,n,p[0],p[1],c) for k,(p,c) in D.items()
               if len(brief(k))==1 for i,n in brief(k)])
        def show(p):
            return [(brief(k),c) for k,c in groups[p][:15]]
        print("largest three classes:")
        for p in sorted(groups,key=lambda p:-len(groups[p]))[:3]:
            print(p,len(groups[p]),show(p))
        print("small classes with total marked 2:")
        for p in list(dict.fromkeys(p for k,(p,c) in D.items() if sum(k)==2))[:15]:
            print(p,show(p))
```
