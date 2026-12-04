```python
import numpy as np
from collections import Counter, defaultdict
from scipy.optimize import linprog
from itertools import product

dirs = [(1,-1,0,0), (1,1,-1,-1), (3,-1,-1,-1)]
def instance(n):
    pts = [(a,b,c,n-a-b-c) for a in range(n+1) for b in range(n-a+1)
           for c in range(n-a-b+1)]
    mult = Counter(tuple(sorted(p)) for p in pts)
    keys = sorted(mult)
    idx = {p:i for i,p in enumerate(keys)}
    rows, kinds = [], []
    for k,d in enumerate(dirs):
        L = defaultdict(Counter)
        i = next(i for i,t in enumerate(d) if abs(t)==1)
        for p in pts:
            v = tuple(x-p[i]*d[i]*y for x,y in zip(p,d))
            L[v][idx[tuple(sorted(p))]] += 1
        for line in sorted({tuple(sorted(v.items())) for v in L.values()}):
            row = np.zeros(len(keys), dtype=int)
            for i,t in line: row[i] = t
            rows.append(row)
            kinds.append(k)
    return keys,np.array([mult[v] for v in keys]),np.array(rows),np.array(kinds)

for n in (19,20,21):
    keys,w,A,k=instance(n)
    T=(n-9)*110
    bad=np.array([(e,m,(T-1-10*e-7*m)//4) for e in range((T-1)//10+1)
                  for m in range((T-1-10*e)//7+1)],dtype=np.int64)
    caps=[[10,7,4]] if n!=20 else [[10,7,4],[17,11,7],[41,29,16]]
    sols=[linprog(-w,A_ub=A,b_ub=np.array(c)[k],method="highs").x for c in caps]
    for s in [1,2,5,10,20,50,100,200,500,1000,2000,5000,10000,100000,1000000]:
        cert=[]
        remaining=bad
        for c,x in zip(caps,sols):
            v=np.floor(s*x+1e-7).astype(np.int64)
            q=np.array([max((A@v)[k==j]) for j in range(3)])
            W=int(w@v)
            cert.append((q.tolist(),W,v.tolist()))
            remaining=remaining[remaining@q>=W]
        if len(remaining)==0:
            print("n",n,"scale",s)
            for q,W,v in cert: print("cap",q,"mass",W,"\n",v)
            break
    else: print("remaining",remaining[:100])
```
