```python
from itertools import permutations
from collections import Counter
import numpy as np
from threadpoolctl import threadpool_limits
import time
threadpool_limits(limits=1)
rng=np.random.default_rng(4332)
for r in (5,6,7,8,9):
    groups=[[] for _ in range((r-1)//2+1)]
    for p in permutations(range(r)):
        asc=[i for i in range(r-1) if p[i]<p[i+1]]
        if (r-2 in asc or any(j==i+1 for i,j in zip(asc,asc[1:]))): continue
        inv=[sum(p.index(i)<p.index(j) for j in range(i+1,r)) for i in range(r-1)]
        groups[len(asc)].append(inv)
    mats=[np.array(group,dtype=float) for group in groups]
    best=1; bad=None
    for _ in range(120 if r<=8 else 36):
        logs=rng.choice([0,.01,.3,np.log(2),np.log(3),2.,4.,8.,12.,22.],(r-1,70))
        g=np.array([np.sum(np.exp(-m@logs),axis=0) for m in mats])
        for h,v in zip(g.T, logs.T):
            roots=np.roots(h[::-1])
            err=max(abs(t.imag)/max(abs(t),1e-100) for t in roots)
            if err>1e-4:
                bad=(v.tolist(),h.tolist(),roots.tolist());break
            roots=sorted(abs(i) for i in roots)
            best=min(best,min((a-b)/(a+b) for a,b in zip(roots[1:],roots)))
        if bad: break
    print(r,best,bad,flush=True)
    if bad:break
```
