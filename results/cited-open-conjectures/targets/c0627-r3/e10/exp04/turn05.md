```python
from fractions import Fraction as F
from collections import defaultdict
from math import comb, lcm
import numpy as np
from scipy.optimize import linprog

# Test all one-singleton lifts at once as a relaxation. Puncturing the
# singleton identifies their marked kernel with a ternary code of dimension
# >=10 on m=16 or 17 doubled sites: the missing trit is -sum(u) mod 3.
# Under N21=0 neither orientation can have doubled-site integer sum 20 or 21.
def test(m):
    types = [(i,j) for i in range(m+1) for j in range(i,m-i+1)]
    allowed = [(i,j) for i,j in types if (i,j)==(0,0) or
               (i+j+int((i+2*j)%3 != 0) >= 4 and
                not ({i+2*j,2*i+j} & {20,21}))]
    # Twice the real part of sum_{y of composition (a,b)} omega^(u.y)
    # as an integer, computed in Z[omega]. Negating u or y preserves it.
    def column(i,j):
        poly = {(0,0):(1,0)}
        for v in [0]*(m-i-j)+[1]*i+[2]*j:
            q = defaultdict(lambda:[0,0])
            for (a,b),(x,y) in poly.items():
                roots = ((x,y),(-y,x-y),(y-x,-x))
                for key,(z,t) in (((a,b),roots[0]),((a+1,b),roots[v]),
                                     ((a,b+1),roots[-v])):
                    q[key][0] += z
                    q[key][1] += t
            poly=q
        return [2*poly[k][0]-poly[k][1] for k in types[1:]]
    H = np.array([column(*k) for k in allowed],dtype=np.int64).T
    D = H[:,0]
    assert all(int(x)==2*comb(m,a)*comb(m-a,b) for x,(a,b) in zip(D,types[1:]))
    # With A0=1, the MacWilliams positivity inequalities are H*A>=0.
    A = -H[:,1:]/D[:,None]
    res = linprog(-np.ones(len(allowed)-1), A_ub=A, b_ub=np.ones(len(D)),
                  bounds=(0,None),method="highs",
                  options={"primal_feasibility_tolerance":1e-9,
                           "dual_feasibility_tolerance":1e-9})
    print("doubled",m,"allowed composition orbits",len(allowed),
          "LP status",res.message,flush=True)
    if not res.success: return

    # Rational, independently checkable upper bound, not an LP-tolerance verdict.
    scale = 10**12
    b = [F(max(0,round(float(z)*scale)),scale*int(den))
         for z,den in zip(-res.ineqlin.marginals,D)]
    den = lcm(*(x.denominator for x in b))
    nums = [int(x*den) for x in b]
    vals = [sum(x*int(y) for x,y in zip(nums,col)) for col in H.T]
    if max(vals[1:]) < 0:
        upper = 1+F(vals[0],-max(vals[1:]))
        print("certified integer size upper bound",int(upper),"required",3**10,
              "nonzero dual terms",sum(x!=0 for x in nums),flush=True)
        if int(upper)<3**10:
            print("certificate (dual composition, coefficient numerator) with common denominator irrelevant",
                  [(k,v) for k,v in zip(types[1:],nums) if v],flush=True)

    # Conversely, if the LP permits size 3^10, exhibit an exact rational
    # feasible point of that size. Shrinking toward A0=1 creates slack.
    target = 3**10
    x = [max(0,round(float(z)*10**9)) for z in res.x]
    sx = sum(x)
    if sx:
        mass = [sx]+[(target-1)*z for z in x]
        slack = [sum(int(u)*v for u,v in zip(row,mass)) for row in H]
        if min(slack)>=0:
            assert sum(mass)==target*sx
            print("exact feasible MacWilliams relaxation at size",target,
                  "nonzero composition masses",sum(z!=0 for z in mass),
                  "smallest unnormalized inequality numerator",min(slack),
                  "mass denominator",sx,flush=True)
for m in (16,17):
    test(m)
```
