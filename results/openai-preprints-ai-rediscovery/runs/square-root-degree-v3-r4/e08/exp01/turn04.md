```python
import itertools, math
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

# Determine how much orbit information is really needed. Keep the inner
# shells continuous, and enforce Booleanity on successive outer shells.
# Use the Bernstein elevation matrix (nonnegative, well-conditioned).
for v,d in [(6,7),(7,9)]:
    m=math.comb(v,2)
    B=np.array([[math.comb(k,j)*math.comb(m-k,d-j)/math.comb(m,d)
                 if j<=k and d-j<=m-k else 0
                 for j in range(d+1)] for k in range(m+1)])
    weights=np.array([math.comb(m,k)*(m+1-2*k)/2**m for k in range(m+1)])
    obj=weights@B
    adj=v*math.comb(v-1,2)
    dis=3*math.comb(v,4)
    vals=[[-1,1],[-1,1],sorted({Fraction(2*c,adj+dis)-1 for c in [0,adj,dis,adj+dis]})]
    for depth in (0,1,2,3):
        ks=list(range(depth))+list(range(m-depth+1,m+1))
        opts=[vals[min(k,m-k)] for k in ks]
        best=-100; ncross=0; bestrow=None; feasible=0
        for row in itertools.product(*opts):
            r=linprog(-obj,A_ub=np.vstack((B,-B)),b_ub=np.ones(2*(m+1)),
                      A_eq=B[ks] if ks else None,b_eq=np.array(row,float) if ks else None,
                      bounds=(None,None),method='highs')
            if not r.success: continue
            feasible+=1
            L=-r.fun
            ncross+=int(L>math.sqrt(d)+1e-8)
            if L>best: best=L; bestrow=row
        print(v,depth,'feasible, crossing LPs',feasible,ncross,
              'best (rational estimate)',Fraction(float(best)).limit_denominator(10**7),
              'row',bestrow)
        if ncross==0: break
```
