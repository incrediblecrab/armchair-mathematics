```python
from math import comb
from fractions import Fraction as F
from functools import cache
import numpy as np
from scipy.optimize import linprog

@cache
def K(n,i,u):
    return sum((-1)**t * comb(i,t)*comb(n-i,u-t)
               for t in range(max(0,u-(n-i)), min(i,u)+1))

# Antipodal odd projection and permutation averaging preserve both
# singleton sums. Write the resulting polynomial in orbit-sum characters.
# A signed measure supported on shell pairs gives an exact upper certificate.
def cert(h,l,w,b,alpha):
    T=[(u,v) for u in range(h+1) for v in range(l+1)
       if w*u+v<=b and (u+v)%2]
    pts=[(i,j) for i in range(h+1) for j in range(l+1)
         if (i,j)<(h-i,l-j)]
    if not T: return F(0),[]
    M=[[K(h,i,u)*K(l,j,v) for u,v in T] for i,j in pts]
    goal=[alpha*h if t==(1,0) else F(l) if t==(0,1) else F(0) for t in T]
    X=np.array(M,dtype=float)
    sol=linprog(-np.array(goal,dtype=float),A_ub=np.vstack([X,-X]),
                b_ub=np.ones(2*len(pts)),bounds=(None,None),method="highs")
    assert sol.success
    y=sol.ineqlin.marginals
    dual=-y[:len(pts)]+y[len(pts):]
    supp=[a for a in range(len(pts)) if abs(dual[a])>1e-10]
    z=[F(float(dual[a])).limit_denominator(10**7) for a in supp]
    def checked():
        return all(sum(v*M[a][j] for a,v in zip(supp,z))==g
                   for j,g in enumerate(goal))
    if not checked():
        import sympy as sp
        U=sp.Matrix([M[a] for a in supp]).T
        z0=sp.linsolve((U,sp.Matrix(goal)))
        assert len(z0)==1
        z=[F(v) for v in next(iter(z0))]
        assert checked()
    return sum(map(abs,z)),[(pts[a],v) for a,v in zip(supp,z)]

for h in range(9):
    # Reflect all heavy signs if A<0; now 3/2 is a safe upper
    # replacement for sqrt(2). Every bound is verified over Q.
    bd,z=cert(h,8-h,2,4,F(3,2))
    print("8 bits",h,"rational upper",bd,"dual size",len(z))
    assert bd<2
bd,z=cert(7,5,4,16,F(2))
print("7+5 exact bound",bd,"certificate",z)
assert bd<4

# Extend the same exclusion search. For w=2 use 99/70 > sqrt(2);
# a failure to exclude need not imply Boolean realizability.
for w,b,alpha,target,hs,ls in [
    (2,4,F(99,70),2,[0,1,2,3,4,5,6,7,8,10,12,16,20],range(17)),
    (4,16,F(2),4,[0,1,2,3,4,5,6,7,8,9,10,12,14],range(13))]:
    for h in hs:
        for l in ls:
            bd,z=cert(h,l,w,b,alpha)
            if bd>target: break
        print("w,h",w,h,"first l not excluded, or None",
              (l,str(bd)) if bd>target else None,flush=True)
```
