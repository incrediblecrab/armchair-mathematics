```python
from math import comb, sqrt
from itertools import product
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

def K(n, k, s):
    return sum((-1)**j * comb(s, j) * comb(n-s, k-j)
               for j in range(max(0,k-n+s), min(k,s)+1))

# Q[u,v] = 16 times the sum of coefficients with u heavy and v light
# variables. Only the odd part is needed. W @ Q is 16 times the
# integer sum of that odd part on each joint Hamming shell.
for n in (1,2,3):
    m = 8
    types = [(u,v) for u in range(n+1) for v in range(m+1)
             if (u+v)%2 and 9*u+4*v <= 22]
    shells = [(i,j) for i in range(n+1) for j in range(m+1)
              if (i,j) < (n-i,m-j)]
    W = np.array([[K(n,i,u)*K(m,j,v) for u,v in types]
                  for i,j in shells])
    sizes = np.array([comb(n,i)*comb(m,j) for i,j in shells])
    gain = np.array([3*(u==1 and v==0)+2*(u==0 and v==1) for u,v in types])
    print("heavy:", n, "types:", types)
    for minimal in (False,True) if n>1 else (False,):
        # If every equal-heavy pair fold loses, the affine coefficient
        # of every pair drops by at least 1/2 between light endpoints
        # (quadratic Boolean heavy slices have half-integral coefficients).
        cap = 4096*np.ones(len(types))
        if minimal:
            cap[types.index((2,1))] = -4*comb(n,2)
        lp = linprog(-gain, A_ub=np.vstack((W,-W)),
                     b_ub=16*np.r_[sizes,sizes],
                     bounds=list(zip(-4096*np.ones(len(types)),cap)), method='highs')
        print("all pairs lose:",minimal,"LP",Fraction(-lp.fun/16).limit_denominator())
        print("dual", [(shells[k%len(shells)],'+' if k<len(shells) else '-',
                        str(Fraction(-v).limit_denominator()))
                       for k,v in enumerate(lp.ineqlin.marginals) if abs(v)>1e-8])
        t, b = len(types), len(shells)
        eq = np.c_[W,-16*np.eye(b)]
        lb = np.r_[[-4096]*t,-sizes]
        ub = np.r_[cap,sizes]
        mip = milp(-np.r_[gain,np.zeros(b)], integrality=np.ones(t+b),
                   bounds=Bounds(lb,ub),constraints=LinearConstraint(eq,0,0),
                   options={"time_limit":20,"mip_rel_gap":0})
        if mip.x is not None:
            print("integer",mip.message,tuple(np.rint(mip.x[:t]).astype(int)),
                  "gain",round(-mip.fun),"/16","upper", -mip.mip_dual_bound)

# Stronger than half-integrality: classify all feasible *aggregate*
# endpoint data on the remaining three heavy bits without any symmetry
# assumption on the actual function.
n=3
masks=range(1<<n)
def chis(s,x): return (-1)**((s&x).bit_count())
rows=[]
for f in product((-1,1),repeat=8):
    a=tuple(sum(f[x]*chis(s,x) for x in masks) for s in masks)
    if a[7]==0:
        rows.append(a)
pairs=(3,5,6)
ends=set()
for a,b in product(rows,repeat=2):
    if all(a[p]<b[p] for p in pairs):
        # Q_odd(0,0) in each heavy degree, including all light levels:
        # scaled by 16, i.e. (16/2) times the endpoint sum/difference.
        ends.add(tuple(sum(a[s]-(-1)**u*b[s] for s in masks if s.bit_count()==u)
                       for u in (0,1,2)))
print("possible endpoint triples for three losing pairs:",len(ends),sorted(ends))
```
