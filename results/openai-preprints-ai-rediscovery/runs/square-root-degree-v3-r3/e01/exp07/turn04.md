```python
from math import comb, sqrt, isqrt
from fractions import Fraction as F
from functools import cache
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

@cache
def K(n,i,u):
    return sum((-1)**t * comb(i,t)*comb(n-i,u-t)
               for t in range(max(0,u-n+i),min(i,u)+1))

# rho = (a+sqrt(a^2+4b))/2. Determine c*rho+d >= 0 exactly.
def ge(a,b,c,d):
    p,q,D = c*a+2*d,c,a*a+4*b
    if not q: return p>=0
    if q>0: return p>=0 or q*q*D>=p*p
    return p>=0 and p*p>=q*q*D

def profile(h,l,a,b):
    return [(u,v) for u in range(h+1) for v in range(l+1)
            if ge(a,b,a-u,b-v)]

def dual(h,l,T,a,b):
    odd=[(u,v) for u,v in T if (u+v)%2]
    pts=[(i,j) for i in range(h+1) for j in range(l+1)
         if (i,j)<(h-i,l-j)]
    # Rational lower bounds on rho and sqrt(rho) => upper coefficients.
    # This upper-bounds A/sqrt(rho)+B/rho since A,B >= 0.
    Q=10**8
    rr=(a*Q+isqrt((a*a+4*b)*Q*Q))//2
    ss=isqrt(rr*Q)
    goal=[F(h*Q,ss) if t==(1,0) else F(l*Q,rr) if t==(0,1)
          else F(0) for t in odd]
    M=[[K(h,i,u)*K(l,j,v) for u,v in odd] for i,j in pts]
    X=np.array(M,dtype=float)
    sol=linprog(-np.array(goal,dtype=float),A_ub=np.vstack([X,-X]),
                b_ub=np.ones(2*len(pts)),bounds=(None,None),method="highs")
    assert sol.success
    if -sol.fun>1+1e-10: return None
    marg=sol.ineqlin.marginals
    dual=-marg[:len(pts)]+marg[len(pts):]
    supp=[i for i in range(len(pts)) if abs(dual[i])>1e-9]
    # Rationalize the dual. Even without exact equality, each primal
    # orbit coefficient has absolute value <= 1 by the Fourier average.
    z=[F(float(dual[i])).limit_denominator(10**10) for i in supp]
    bound=sum(map(abs,z))+sum(abs(g-sum(v*M[i][j] for i,v in zip(supp,z)))
                              for j,g in enumerate(goal))
    return bound if bound<=1 else None

def integer_profile(h,l,T,r):
    pts=[(i,j) for i in range(h+1) for j in range(l+1)]
    mult=[comb(h,i)*comb(l,j) for i,j in pts]
    N=2**(h+l)
    # Integer shell counts of negative outputs. Impose balance and
    # all forbidden orbit Fourier sums, even as well as odd.
    R=np.array([[K(h,i,u)*K(l,j,v) for i,j in pts] for u,v in pts
                if (u,v)==(0,0) or (u,v) not in T],dtype=float)
    rhs=R@np.array(mult)/2
    c=np.array([2*((h-2*i)/sqrt(r)+(l-2*j)/r)/N for i,j in pts])
    sol=milp(c,integrality=np.ones(len(c)),bounds=Bounds(np.zeros(len(c)),mult),
             constraints=LinearConstraint(R,rhs,rhs),
             options={"time_limit":0.8,"mip_rel_gap":0.0})
    val=None if sol.x is None else round(-c@np.rint(sol.x),7)
    bd=getattr(sol,"mip_dual_bound",None)
    return val,None if bd is None else round(-bd,7)

for n in [6,7,8,9,10,11,12]:
    num=passes=0
    exceptions=[]
    for h in range(n+1):
        l=n-h
        seen=set()
        for a in range(h+1):
            for b in range(l+1):
                if (a+b)%2!=1 or a+b<=1: continue
                r=(a+sqrt(a*a+4*b))/2
                T=profile(h,l,a,b)
                if tuple(T) in seen: continue
                seen.add(tuple(T))
                num+=1
                if dual(h,l,T,a,b) is not None:
                    passes+=1
                else:
                    val,bd=integer_profile(h,l,T,r) if n<=10 else (None,None)
                    exceptions.append((h,a,b,val,bd))
    print("n, thresholds with nonlinear odd terms, rigorous dual exclusions:",
          n,num,passes,flush=True)
    print("other (h,a,b,integer-profile lower, solver upper):",
          exceptions if n<=10 else (len(exceptions),exceptions[:8]),flush=True)
```
