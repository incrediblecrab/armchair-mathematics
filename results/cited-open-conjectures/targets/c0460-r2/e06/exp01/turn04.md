```python
from math import isqrt
from fractions import Fraction
from time import monotonic
import numpy as np

# Presolve the minimum-cost f-factor itself: with x_i=1/sqrt(d_i)
# and q <= min x_i, the vertex prices q*x_i-q*q/2 are dual feasible,
# since the reduced cost of ij is (x_i-q)*(x_j-q) >= 0.
# Thus sum(a_i/d_i)-2*min W <= sum a_i*(x_i-q)^2. This can certify
# *every* f-factor in a whole knapsack bucket without solving them singly.
T = 1000
def run(k):
    K = 2*k-2
    J = 6*K
    top = K+3
    u = np.array([0]+[isqrt(T*T//d) for d in range(1,top+1)],dtype=np.int64)
    y = np.maximum(0,u[2]-u-1)
    p = np.zeros_like(u)
    p[3] = 13
    p[4:] = np.minimum(2*y[3]*y[4:]//T-13,(2*y[4]*y[4:]-y[4]**2)//T)
    assert np.all(T*(p[3:,None]+p[None,3:])<=2*y[3:,None]*y[None,3:])

    # For fixed c,b each score is affine in a for a>=3, including convex
    # combinations of the two scores; a=3,c suffice on that interval.
    c,b,a = np.array([(c,b,a) for c in range(2,K+3) for b in (0,1)
                      if c+b>=3 for a in sorted({0,1,2,min(3,c),c})],
                     dtype=np.int64).T
    s,d = c-2,c+b
    wJ = np.where(a<3,J*a//(a+1),J+6*(a-3)*s)
    hterm = T*(J*(260*a-520*b)-520*wJ)
    non = (c-a)*(u[2]+1-u[d])**2+b*(T-u[d])**2
    B = (c*(u[2]+1-u[d])**2+b*(T-u[d])**2+T-1)//T
    old = J*T*(B-a*p[d])+hterm
    neg = -10**16
    def bound(values,D,target):
        valid = d<=D
        assert np.max(values[valid & (s==0)])<=0
        # The maximum D is attained. Remove one such endpoint and apply
        # unbounded exact-weight knapsack to the remaining positive excess.
        best = np.full(K+1,neg,dtype=np.int64)
        np.maximum.at(best,s[valid],values[valid])
        atD = d==D
        take = atD & (s>0)
        if not np.any(take): return None
        if max((K*int(v))//int(t) for t,v in enumerate(best) if t and v!=neg)<=target:
            return 0  # certified nonpositive, not necessarily equal to zero
        dp = np.zeros(K+1,dtype=np.int64)
        last = min(K,D-2)
        for t in range(1,K+1):
            n = min(t,last)
            dp[t] = np.max(best[1:n+1]+dp[t-n:t][::-1])
        return int(np.max(values[take]+dp[K-s[take]]))-target

    old_live, joint_live, unresolved = [],[],[]
    worst_new = None
    # At D=3 a possible marked c=2 endpoint has zero excess, but all
    # positive-excess endpoints also have d=3, so 'take' is still valid.
    for D in range(3,top+1):
        tar = J*T*(480*D+520*k)
        x = bound(old,D,tar)
        if x is None or x<=0: continue
        old_live.append(D)
        # q = u[D]/T. Round sqrt terms outward by at most 1/T.
        new = J*(non+a*(u[d]+1-u[D])**2)+hterm
        z = bound(new,D,tar)
        if z is None: continue
        if worst_new is None or z>worst_new[0]: worst_new=(z,D)
        if z<=0: continue
        joint_live.append(D)
        # A convex combination may rule out the intersection even if
        # both individual relaxations have positive, different maximizers.
        for j in (4,2,6,1,3,5,7):
            if bound(j*old+(8-j)*new,D,8*tar)<=0: break
        else:
            unresolved.append(D)
    return old_live,joint_live,unresolved,worst_new,J*T*T

start = monotonic()
for k in range(55,181):
    o,j,v,w,den = run(k)
    if k<=60 or k%5==0 or j or v:
        print("k",k,"old buckets",(min(o),max(o),len(o)) if o else None,
              "positive after separate bounds",j,"after mixing",v,
              "dual bound on old-live buckets",
              (str(Fraction(w[0],den)),w[1]) if w else None,flush=True)
    if v or monotonic()-start>200:
        print("last rank tested",k,"elapsed",round(monotonic()-start,2))
        break
```
