```python
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

# Absorb the bias correction first: h=a+b f has range [0,1], mean
# 1/4, the same degree bound, and signed slope b times that of f.
D = 3 * 4**8
for j in range(9):
    k = 8-j
    cells = [(u,v) for u in range(j+1) for v in range(k+1)]
    sizes = [comb(j,u)*comb(k,v) for u,v in cells]
    Q = [3*3**(8-u-v) for u,v in cells]
    L = [4*(4*(u-v)-(j-k))*3**(8-u-v) for u,v in cells]
    rows = [Q]
    for a,b in cells:
        if a+b > 4:
            rows.append([(-1)**(a+b-u-v)*comb(j-u,a-u)*comb(k-v,b-v)
                         if u<=a and v<=b else 0 for u,v in cells])
    rhs = [D//4]+[0]*(len(rows)-1)
    r = linprog(-np.array(L), A_eq=rows, b_eq=rhs,
                bounds=list(zip([0]*len(cells),sizes)), method="highs")
    assert r.success

    # A proposed equality multiplier y gives the exact upper bound
    # y.rhs + sum_c size_c * max(0,L_c-(y.rows)_c) on D * slope.
    # No solver status or floating-point bound is needed to certify this.
    y = [F(float(-x)).limit_denominator(10**7) for x in r.eqlin.marginals]
    def bound(y):
        return (sum(a*b for a,b in zip(y,rhs)) +
                sum(s*max(0,l-sum(t*row[c] for t,row in zip(y,rows)))
                    for c,(s,l) in enumerate(zip(sizes,L))))/D
    U = bound(y)
    A = [F(float(x)).limit_denominator(10**7) for x in r.x]
    assert all(0<=a<=s for a,s in zip(A,sizes))
    assert all(sum(a*x for a,x in zip(A,row))==v for row,v in zip(rows,rhs))
    lower = sum(a*l for a,l in zip(A,L))/D
    print(j, "primal", lower, "dual", U, "gap", U-lower, flush=True)
    assert U<2
```
