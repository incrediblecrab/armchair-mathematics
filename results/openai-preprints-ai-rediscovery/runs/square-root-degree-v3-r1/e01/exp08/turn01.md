```python
from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

# A[u,v] counts the true entries with u ones among the j positive
# coordinates and v among the other k. These are necessary constraints
# without assuming that the truth table itself is permutation-invariant.
D = 3 * 4**8
for j in range(9):
    k = 8-j
    cells = [(u,v) for u in range(j+1) for v in range(k+1)]
    N = len(cells)
    sizes = [comb(j,u)*comb(k,v) for u,v in cells]
    eq = []
    for a,b in cells:
        if a+b > 4:
            # Sum the (a+b)-fold Boolean-lattice differences at the origin
            # over all supports of type (a,b). Each difference must vanish.
            eq.append([(-1)**(a+b-u-v)*comb(j-u,a-u)*comb(k-v,b-v)
                       if u<=a and v<=b else 0 for u,v in cells])
    Q = np.array([3*3**(8-u-v) for u,v in cells], dtype=int)
    L = np.array([4*(4*(u-v)-(j-k))*3**(8-u-v) for u,v in cells], dtype=int)
    # Maximize t with D*t <= D*(L-8q), D*t <= D*(3L-8(1-q)).
    rows = [r+[0] for r in eq] + [list(8*Q-L)+[1], list(-8*Q-3*L)+[1]]
    con = LinearConstraint(rows, [0]*len(eq)+[-np.inf]*2, [0]*len(eq)+[0,-8*D])
    bd = Bounds([0]*N+[-10*D], sizes+[10*D])
    for integer in (False,True):
        res = milp([0]*N+[-1],integrality=[int(integer)]*N+[0],
                   bounds=bd,constraints=con,
                   options={"time_limit":12,"mip_rel_gap":0})
        if res.x is None:
            print(j, "integer" if integer else "LP", res.message, flush=True)
            continue
        if not integer:
            print(j,"LP margin",round(res.x[-1]/D,7),end="; ")
            continue
        A = np.rint(res.x[:-1]).astype(int)
        assert np.all(np.array(eq)@A==0) and all(0<=a<=s for a,s in zip(A,sizes))
        q = Fraction(int(Q@A),D)
        ell = Fraction(int(L@A),D)
        margin = min(ell-8*q,3*ell-8*(1-q))
        print("integer",res.status,"q",q,"signed L",ell,"margin",margin,
              "counts",list(map(int,A)) if margin>0 else "-",flush=True)
```
