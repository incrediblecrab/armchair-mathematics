```python
from math import comb, prod, sqrt
from itertools import product
from functools import cache
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

@cache
def K(n,t,k):
    return sum((-1)**i*C(t,i)*C(n-t,k-i) for i in range(t+1))

# z[k] is the number of -1 values on the orbit k. For binary-orbit
# searches z[k] instead indicates an entire orbit with output -1.
def profile(groups,weights,budget,heavyWeight,balanced=True,full=False,field=0):
    idx=list(product(*(range(n+1) for n in groups)))
    N=2**sum(groups)
    mult=np.array([prod(C(n,k) for k,n in zip(v,groups)) for v in idx])
    score=np.array([field+sum((n-2*k)*(heavyWeight if w>1 else 1)
                              for n,k,w in zip(groups,v,weights)) for v in idx])
    rows=[]
    for t in idx:
        if sum(x*w for x,w in zip(t,weights))>budget or (balanced and not any(t)):
            rows.append([prod(K(n,a,k) for n,a,k in zip(groups,t,v)) for v in idx])
    R=np.array(rows,dtype=float).reshape(-1,len(idx))
    rhs=R.sum(axis=1)/2
    if not full:
        R=R/mult
    ub=np.ones(len(idx)) if full else mult
    obj=2*score*(mult if full else 1)/N
    offset=score@mult/N
    return idx,obj,offset,R,rhs,ub

def upper(args):
    idx,c,off,R,b,ub=args
    lp=linprog(c,A_eq=R,b_eq=b,bounds=list(zip(0*ub,ub)),method="highs")
    return off-lp.fun

def integer(args,lim):
    idx,c,off,R,b,ub=args
    sol=milp(c,integrality=np.ones(len(c)),bounds=Bounds(ub*0,ub),
             constraints=LinearConstraint(R,b,b),
             options={"time_limit":lim,"mip_rel_gap":0.0})
    val=None if sol.x is None else round(off-c@np.rint(sol.x),7)
    bd=getattr(sol,"mip_dual_bound",None)
    return val,None if bd is None else round(off-bd,7),sol

for h in range(9):
    p=profile((h,8-h),(2,1),4,sqrt(2))
    val,bd,_=integer(p,2)
    print("8 bits, heavy",h,"continuous / integer-profile feasible / upper",
          round(upper(p),7),val,bd,flush=True)
p=profile((7,5),(4,1),16,2)
val,bd,_=integer(p,3)
print("7+5 continuous / integer-profile feasible / upper",upper(p),val,bd,flush=True)

# For an antipodally odd 7+5 gate, heavy quartics vanish. For each
# light magnetization m>0 the heavy slice can be chosen independently
# of degree <=3: define the opposite slice by negated input/output.
# A heavy cubic then has an even light coefficient, hence light degree <=4.
for m in (1,3,5):
    p=profile((7,),(2,),6,2,balanced=False,field=m)
    val,bd,sol=integer(p,4)
    print("odd 7+5 slice m",m,"continuous / integer-profile feasible / upper",
          upper(p),val,bd,flush=True)

# Search for actual symmetric-within-block gates. No symmetry assumption
# is made for the necessary upper bounds above.
for groups,weights,budget,a,target in [
    ((1,3,4),(2,1,1),4,sqrt(2),2),
    ((2,3,3),(2,1,1),4,sqrt(2),2),
    ((1,2,2,3),(2,2,1,1),4,sqrt(2),2),
    ((2,2,2,2),(2,2,1,1),4,sqrt(2),2),
    ((2,2,3,5),(4,4,4,1),16,2,4),
]:
    p=profile(groups,weights,budget,a,full=True)
    val,bd,sol=integer(p,8)
    print("actual block-symmetric",groups,weights,"feasible / upper",val,bd,flush=True)
    if val is not None and val>target+1e-8:
        print("candidate negative orbits",[v for v,x in zip(p[0],sol.x) if x>.5],flush=True)
```
