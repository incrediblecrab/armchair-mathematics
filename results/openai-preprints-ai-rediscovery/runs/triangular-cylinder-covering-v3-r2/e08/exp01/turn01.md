```python
import numpy as np
from itertools import permutations
from collections import Counter, defaultdict
from scipy.optimize import linprog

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
            v = tuple(x - p[i]*d[i]*y for x,y in zip(p,d))
            L[v][idx[tuple(sorted(p))]] += 1
        for line in sorted({tuple(sorted(v.items())) for v in L.values()}):
            row = np.zeros(len(keys), dtype=int)
            for i,t in line: row[i] = t
            rows.append(row)
            kinds.append(k)
    return keys,np.array([mult[v] for v in keys]),np.array(rows),np.array(kinds)

for n in (19,20,21):
    keys,w,A,k=instance(n)
    caps=[[1,.7,.4]]
    if n==20: caps += [[1,11/17,7/17],[1,29/41,16/41]]
    for cap in caps:
        r=linprog(-w,A_ub=A,b_ub=np.array(cap)[k],method="highs")
        print(n,cap,"variables, rows",A.shape[::-1],"optimum",-r.fun,
              "positive",sum(r.x>1e-8))
        from fractions import Fraction
        z=[Fraction(x).limit_denominator(10**6) for x in r.x]
        from math import lcm
        den=lcm(*(x.denominator for x in z))
        print("common denominator",den if den<10**8 else ">1e8")
        for scale in [100,1000,10000,10000000]:
            v=np.rint(r.x*scale).astype(int)
            print(scale,tuple(int(max((A@v)[k==j])) for j in range(3)),int(w@v))
```
