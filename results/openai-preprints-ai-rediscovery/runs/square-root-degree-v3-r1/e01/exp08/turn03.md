```python
from fractions import Fraction as F
from math import comb
from itertools import combinations
import numpy as np
from scipy.optimize import linprog

# Find short, independently checkable certificates of strict impossibility.
# A certificate may discard most degree equations; seek one with few rows.
D = 3*4**8
for j in range(9):
    k = 8-j
    cells = [(u,v) for u in range(j+1) for v in range(k+1)]
    S = [comb(j,u)*comb(k,v) for u,v in cells]
    Q = [3*3**(8-u-v) for u,v in cells]
    L = [4*(4*(u-v)-(j-k))*3**(8-u-v) for u,v in cells]
    H = {(a,b): [(-1)**(a+b-u-v)*comb(j-u,a-u)*comb(k-v,b-v)
                 if u<=a and v<=b else 0 for u,v in cells]
         for a,b in cells if a+b>4}
    def certify(rows,y):
        return (y[0]*F(D,4) + sum(s*max(0,l-sum(t*x for t,x in zip(y,col)))
                  for s,l,col in zip(S,L,zip(*rows))))/D
    def search():
        for m in range(len(H)+1):
            for keys in combinations(H,m):
                rows = [Q]+[H[key] for key in keys]
                r = linprog(-np.array(L), A_eq=rows,b_eq=[D//4]+[0]*m,
                            bounds=[(0,s) for s in S],method="highs")
                if -r.fun/D>=2: continue
                for d in [1,2,4,8,16,64,256,1024,10**7]:
                    y = [F(float(-x)).limit_denominator(d) for x in r.eqlin.marginals]
                    U = certify(rows,y)
                    if U<2: return keys,y,U
        raise AssertionError
    keys,y,U = search()
    print(j,"mean multiplier",str(y[0]),"difference multipliers",
          [(a,b,str(t)) for (a,b),t in zip(keys,y[1:])],"upper",str(U),flush=True)
```
